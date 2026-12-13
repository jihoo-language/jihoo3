import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

namespace Kernel

inductive Term where
  | tru
  | fls
  | var (index : Int)

inductive Ty where
  | bool
  | empty
  deriving DecidableEq, Lean.ToExpr

abbrev Context := List Ty

-- A context lists assumptions from index zero. The rules describe positions
-- structurally, without using a slice, a length test or the checker.
inductive Lookup : Context → Nat → Ty → Prop where
  | here : Lookup (a :: Γ) 0 a
  | there : Lookup Γ n a → Lookup (b :: Γ) (n + 1) a

inductive Derives (Γ : Context) : Term → Ty → Prop where
  | tru : Derives Γ .tru .bool
  | fls : Derives Γ .fls .bool
  | var : Lookup Γ n a → Derives Γ (.var (.ofNat n)) a

theorem no_empty (t : Term) : ¬Derives [] t .empty := by
  intro d
  cases d with
  | var h => cases h

-- Weakening adds one assumption at the head. This relation describes
-- the change of syntax without referring to machine integers or a checker.
inductive Shift : Term → Term → Prop where
  | tru : Shift .tru .tru
  | fls : Shift .fls .fls
  | var : Shift (.var (.ofNat n)) (.var (.ofNat (n + 1)))

theorem weakening (d : Derives Γ t a) (b : Ty) :
    ∃ u, Shift t u ∧ Derives (b :: Γ) u a := by
  cases d with
  | tru => exact ⟨_, .tru, .tru⟩
  | fls => exact ⟨_, .fls, .fls⟩
  | var h => exact ⟨_, .var, .var (.there h)⟩

theorem Lookup.tail (h : Lookup (b :: Γ) (n + 1) a) : Lookup Γ n a := by
  generalize eq : n + 1 = m at h
  cases h with
  | here => exact Nat.noConfusion eq
  | there old =>
    rw [Nat.succ.inj eq]
    exact old

theorem Shift.reflect (s : Shift t u) (d : Derives (b :: Γ) u a) : Derives Γ t a := by
  cases s with
  | tru | fls => cases d <;> constructor
  | var =>
    cases d with
    | var h => exact .var h.tail

def maxI64 : Nat := 2 ^ 63 - 1

theorem index_limits :
    Int64.minValue.toInt = Int.negSucc maxI64 ∧ Int64.maxValue.toInt = Int.ofNat maxI64 :=
  ⟨rfl, rfl⟩

def Fits : Term → Prop
  | .tru | .fls => True
  | .var (.ofNat n) | .var (.negSucc n) => n ≤ maxI64

-- The literal arms and the variable arm have disjoint patterns.
structure Arm where
  value : Bool
  ty : Ty
  result : Bool
  deriving Lean.ToExpr

inductive Test where
  | nonnegative
  | belowLength
  | sameType
  deriving Lean.ToExpr

inductive ShiftTest where
  | nonnegative
  | below (limit : Nat)
  deriving Lean.ToExpr

structure Program where
  literals : List Arm
  guards : List Test
  shiftGuards : List ShiftTest
  increment : Nat
  deriving Lean.ToExpr

-- Keep the renderer in characters so the kernel can check equality with
-- the source literal without repeatedly appending UTF-8 byte arrays.
elab "chars% " s:str : term => return Lean.toExpr s.getString.toList

def Arm.line (a : Arm) : List Char :=
  let t := if a.value then chars% "True" else chars% "False"
  let ty := match a.ty with | .bool => chars% "Bool" | .empty => chars% "Empty"
  chars% "        (" ++ t ++ chars% ", " ++ ty ++ chars% ") => " ++
    (if a.result then chars% "true" else chars% "false")

def Test.text : Test → List Char
  | .nonnegative => chars% "i >= 0"
  | .belowLength => chars% "i < ctx.len"
  | .sameType => chars% "ctx[i] == ty"

def ShiftTest.text : ShiftTest → List Char
  | .nonnegative => chars% "i >= 0"
  | .below n => chars% "i < " ++ Nat.toDigits 10 n

def shiftPrefix := chars% "        Var(i) if "
def shiftResult := chars% " => Some(Term.Var(i + "
def varPrefix := chars% "        (Var(i), _) => "

def render (p : Program) : String := String.ofList (
  chars% "pub enum Term { True, False, Var(i64) }\n\n#[derive(Eq)]\npub enum Ty { Bool, Empty }\n\n" ++
  chars% "pub fn check_in(ctx: [Ty], term: Term, ty: Ty) -> bool {\n    match (term, ty) {\n" ++
  p.literals.flatMap (fun a => a.line ++ ['\n']) ++
  varPrefix ++ List.intercalate (chars% " && ") (p.guards.map Test.text) ++ chars% "\n    }\n}\n\n" ++
  chars% "pub fn check(term: Term, ty: Ty) -> bool {\n    check_in([], term, ty)\n}\n\n" ++
  chars% "pub fn weaken(term: Term) -> Option(Term) {\n    match term {\n" ++
  chars% "        True | False => Some(term)\n" ++
  shiftPrefix ++ List.intercalate (chars% " && ") (p.shiftGuards.map ShiftTest.text) ++
  shiftResult ++ Nat.toDigits 10 p.increment ++ chars% "))\n        Var(_) => None\n    }\n}\n")

def source : String := include_str "../kernel/typing.jh"

-- The elaborator proposes the literal answers, both guard sequences and
-- the decimal constants. The kernel checks the rendering against the file.
def program : Program := by_elab
  let possible : List Arm :=
    [true, false].flatMap fun t =>
      [Ty.bool, .empty].flatMap fun a =>
        [false, true].map fun b => ⟨t, a, b⟩
  let lines := source.splitOn "\n"
  let literals := lines.filterMap fun line => possible.find? fun a => a.line == line.toList
  let tests := [Test.nonnegative, .belowLength, .sameType]
  let guards := lines.flatMap fun line =>
    if line.startsWith (String.ofList varPrefix) then
      ((line.drop varPrefix.length).toString.splitOn " && ").filterMap fun s =>
        tests.find? fun t => t.text == s.toList
    else []
  let shift? := lines.findSome? fun line => do
    let body ← line.dropPrefix? (String.ofList shiftPrefix)
    let [condition, result] := body.toString.splitOn (String.ofList shiftResult) | none
    let checks ← (condition.splitOn " && ").mapM fun test => do
      if test == "i >= 0" then return ShiftTest.nonnegative
      let n ← (← test.dropPrefix? "i < ").toNat?
      return ShiftTest.below n
    let amount ← (← result.dropSuffix? "))").toNat?
    return (checks, amount)
  let some (checks, amount) := shift? | throwError "unsupported variable shift in kernel/typing.jh"
  return Lean.toExpr (Program.mk literals guards checks amount)

set_option maxRecDepth 4096 in
theorem exact_source : render program = source := by
  run_tac
    unless render program == source do
      throwError "kernel/typing.jh differs from the verified syntax"
    -- Submit Eq.refl source directly. The kernel checks definitional equality
    -- once, without the elaborator also reducing the entire rendering.
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``source))

-- The possible observations at one signed index. A missing slot traps
-- only if evaluation actually reaches the subscript.
structure Slot where
  nonnegative : Bool
  belowLength : Bool
  value : Option Ty

def observe (Γ : Context) : Int → Slot
  | .negSucc _ => ⟨false, true, none⟩
  | .ofNat n => ⟨true, decide (n < Γ.length), if h : n < Γ.length then some Γ[n] else none⟩

def Test.eval (s : Slot) (a : Ty) : Test → Option Bool
  | .nonnegative => some s.nonnegative
  | .belowLength => some s.belowLength
  | .sameType => s.value.map fun b => decide (b = a)

-- A failed test or an invalid subscript stops the conjunction.
def evalGuards (s : Slot) (a : Ty) (guards : List Test) : Option Bool :=
  guards.foldl (fun result g =>
    match result with
    | some true => g.eval s a
    | some false => some false
    | none => none) (some true)

def run (p : Program) (Γ : Context) (t : Term) (a : Ty) : Option Bool :=
  let literal := fun b => p.literals.findSome? fun arm =>
    if arm.value = b ∧ arm.ty = a then some arm.result else none
  match t with
  | .tru => literal true
  | .fls => literal false
  | .var i => evalGuards (observe Γ i) a p.guards

-- Connect structural lookup to the source interpretation for any context.
theorem Lookup.read (d : Lookup Γ n a) : ∃ h : n < Γ.length, Γ[n] = a := by
  induction d with
  | here => exact ⟨Nat.zero_lt_succ _, rfl⟩
  | there _ ih =>
    obtain ⟨h, eq⟩ := ih
    exact ⟨Nat.succ_lt_succ h, eq⟩

theorem Derives.fits (d : Derives Γ t a) (len : Γ.length ≤ maxI64) : Fits t := by
  cases d with
  | tru | fls => exact True.intro
  | var h =>
    obtain ⟨lt, _⟩ := h.read
    exact Nat.le_trans (Nat.le_of_lt lt) len

theorem lookupAt (Γ : Context) (n : Nat) (h : n < Γ.length) : Lookup Γ n Γ[n] := by
  induction Γ generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons b Γ ih =>
    cases n with
    | zero => exact .here
    | succ n => exact .there (ih n (Nat.lt_of_succ_lt_succ h))

theorem Lookup.slot (d : Lookup Γ n a) :
    observe Γ (.ofNat n) = ⟨true, true, some a⟩ := by
  obtain ⟨h, eq⟩ := d.read
  dsimp only [observe]
  rw [decide_eq_true h, dite_eq_left h, eq]

theorem outside (h : ¬ n < Γ.length) :
    observe Γ (.ofNat n) = ⟨true, false, none⟩ := by
  dsimp only [observe]
  rw [decide_eq_false h, dite_eq_right h]

theorem total (Γ : Context) (t : Term) (a : Ty) : (run program Γ t a).isSome := by
  cases t with
  | tru | fls => cases a <;> rfl
  | var i =>
    cases i with
    | negSucc _ => rfl
    | ofNat n =>
      dsimp only [run]
      cases Decidable.em (n < Γ.length) with
      | inl h =>
        rw [(lookupAt Γ n h).slot]
        rfl
      | inr h =>
        rw [outside h]
        rfl

theorem sound (Γ : Context) (t : Term) (a : Ty)
    (h : run program Γ t a = some true) : Derives Γ t a := by
  cases t with
  | tru | fls =>
    cases a with
    | bool => constructor
    | empty => cases h
  | var i =>
    cases i with
    | negSucc _ => cases h
    | ofNat n =>
      dsimp only [run] at h
      cases Decidable.em (n < Γ.length) with
      | inl lt =>
        have d := lookupAt Γ n lt
        rw [d.slot] at h
        have eq : Γ[n] = a := of_decide_eq_true (Option.some.inj h)
        rw [← eq]
        exact .var d
      | inr ge =>
        rw [outside ge] at h
        cases h

theorem complete (d : Derives Γ t a) : run program Γ t a = some true := by
  cases d with
  | tru | fls => rfl
  | var h =>
    dsimp only [run]
    rw [h.slot]
    cases a <;> rfl

def checkIn (Γ : Context) (t : Term) (a : Ty) : Bool :=
  (run program Γ t a).get (total Γ t a)

theorem evaluates (Γ : Context) (t : Term) (a : Ty) :
    run program Γ t a = some (checkIn Γ t a) :=
  (Option.some_get (total Γ t a)).symm

theorem check_iff (Γ : Context) (t : Term) (a : Ty) :
    checkIn Γ t a = true ↔ Derives Γ t a := by
  constructor
  · intro h
    apply sound
    rw [evaluates, h]
  · intro d
    exact Option.some.inj ((evaluates Γ t a).symm.trans (complete d))

theorem variable_iff (Γ : Context) (i : Int) (a : Ty) :
    checkIn Γ (.var i) a = true ↔
      ∃ n : Nat, i = .ofNat n ∧ ∃ h : n < Γ.length, Γ[n] = a := by
  refine (check_iff Γ (.var i) a).trans ?_
  constructor
  · intro d
    cases d with
    | var h => exact ⟨_, rfl, h.read⟩
  · rintro ⟨n, rfl, lt, rfl⟩
    exact .var (lookupAt Γ n lt)

def check (t : Term) (a : Ty) : Bool := checkIn [] t a

theorem closed_iff (t : Term) (a : Ty) : check t a = true ↔ Derives [] t a :=
  check_iff [] t a

theorem reject_empty (t : Term) : check t .empty = false :=
  Bool.eq_false_iff.mpr fun h => no_empty t ((closed_iff t .empty).mp h)

theorem assume_empty : checkIn [.empty] (.var 0) .empty = true :=
  (check_iff _ _ _).mpr (.var .here)

def ShiftTest.eval (i : Int) : ShiftTest → Bool
  | .nonnegative => decide (0 ≤ i)
  | .below limit =>
    match i with
    | .negSucc _ => true
    | .ofNat n => decide (n < limit)

-- The outer option records whether evaluation finishes without overflow.
-- The inner option is the result returned to the Jihoo caller.
def checkedVar (j : Int) : Option (Option Term) :=
  match j with
  | .ofNat n | .negSucc n =>
    if n ≤ maxI64 then some (some (.var j)) else none

def runWeaken (p : Program) (t : Term) : Option (Option Term) :=
  match t with
  | .tru | .fls => some (some t)
  | .var i =>
    if p.shiftGuards.all (ShiftTest.eval i) then checkedVar (i + .ofNat p.increment)
    else some none

theorem run_index (n : Nat) :
    runWeaken program (.var (.ofNat n)) =
      some (if n < maxI64 then some (.var (.ofNat (n + program.increment))) else none) := by
  have test : program.shiftGuards.all (ShiftTest.eval (.ofNat n)) =
      decide (n < maxI64) := Bool.and_true _
  dsimp only [runWeaken]
  rw [test]
  cases Decidable.em (n < maxI64) with
  | inl h =>
    rw [decide_eq_true h, ite_eq_left h]
    have step : program.increment ≤ 1 := by decide
    have safe := Nat.le_trans (Nat.add_le_add_left step n) (Nat.succ_le_of_lt h)
    exact ite_eq_left safe
  | inr h =>
    rw [decide_eq_false h, ite_eq_right h]
    rfl

theorem weaken_total (t : Term) : (runWeaken program t).isSome := by
  cases t with
  | tru | fls => rfl
  | var i =>
    cases i with
    | negSucc _ => rfl
    | ofNat n =>
      rw [run_index]
      rfl

def weaken (t : Term) : Option Term :=
  (runWeaken program t).get (weaken_total t)

theorem evaluates_weaken (t : Term) : runWeaken program t = some (weaken t) :=
  (Option.some_get (weaken_total t)).symm

theorem weaken_index (n : Nat) :
    weaken (.var (.ofNat n)) =
      if n < maxI64 then some (.var (.ofNat (n + 1))) else none :=
  Option.some.inj ((evaluates_weaken _).symm.trans (run_index n))

-- A nonnegative index within the signed range keeps all its bits on encoding.
private theorem word_of_small (h : n ≤ maxI64) : n % 2 ^ 64 = n := by
  have lt : n < 2 ^ 64 := Nat.lt_of_le_of_lt h (by decide)
  cases n with
  | zero => rfl
  | succ _ => exact ite_eq_right (Nat.not_le_of_gt lt)

private theorem int64_step (h : n < maxI64) :
    (Int64.ofNat n + 1).toInt = Int.ofNat (n + 1) := by
  have fits := Nat.succ_le_of_lt h
  have value : (Int64.ofNat n + 1).toBitVec.toNat = n + 1 := by
    change (n % 2 ^ 64 + 1) % 2 ^ 64 = n + 1
    rw [word_of_small (Nat.le_of_lt h), word_of_small fits]
  have sign : 2 * (n + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 fits) (by decide)
  unfold Int64.toInt BitVec.toInt
  rw [value, ite_eq_left sign]
  rfl

theorem weaken_i64 (n : Nat) (h : n < maxI64) :
    weaken (.var (.ofNat n)) = some (.var ((Int64.ofNat n + 1).toInt)) := by
  rw [weaken_index, ite_eq_left h, int64_step h]

theorem weaken_iff (t u : Term) : weaken t = some u ↔ Shift t u ∧ Fits u := by
  constructor
  · intro h
    cases t with
    | tru =>
      cases h
      exact ⟨.tru, True.intro⟩
    | fls =>
      cases h
      exact ⟨.fls, True.intro⟩
    | var i =>
      cases i with
      | negSucc _ => cases h
      | ofNat n =>
        rw [weaken_index] at h
        cases Decidable.em (n < maxI64) with
        | inl lt =>
          rw [ite_eq_left lt] at h
          cases h
          exact ⟨.var, Nat.succ_le_of_lt lt⟩
        | inr ge =>
          rw [ite_eq_right ge] at h
          cases h
  · rintro ⟨s, fit⟩
    cases s with
    | tru | fls => rfl
    | var => rw [weaken_index, ite_eq_left (Nat.lt_of_succ_le fit)]

-- The forward direction also guarantees a result for every accepted term.
-- The reverse direction rules out capture by the new assumption.
theorem check_weaken (Γ : Context) (b : Ty) (t : Term) (a : Ty) (room : Γ.length < maxI64) :
    checkIn Γ t a = true ↔ ∃ u, weaken t = some u ∧ checkIn (b :: Γ) u a = true := by
  constructor
  · intro h
    obtain ⟨u, s, d⟩ := weakening ((check_iff Γ t a).mp h) b
    have fit := d.fits (Nat.succ_le_of_lt room)
    exact ⟨u, (weaken_iff t u).mpr ⟨s, fit⟩, (check_iff _ _ _).mpr d⟩
  · rintro ⟨u, h, accept⟩
    have s := ((weaken_iff t u).mp h).1
    exact (check_iff _ _ _).mpr (s.reflect ((check_iff _ _ _).mp accept))

-- The checker and weakening operation belong to the same Jihoo source.
theorem verified :
    render program = source ∧
    (∀ Γ t a, run program Γ t a = some (checkIn Γ t a) ∧
      (checkIn Γ t a = true ↔ Derives Γ t a)) ∧
    (∀ t a, check t a = true ↔ Derives [] t a) ∧
    (∀ t, runWeaken program t = some (weaken t)) ∧
    (∀ t u, weaken t = some u ↔ Shift t u ∧ Fits u) ∧
    (∀ n, n < maxI64 → weaken (.var (.ofNat n)) = some (.var ((Int64.ofNat n + 1).toInt))) ∧
    (∀ Γ b t a, Γ.length < maxI64 → (checkIn Γ t a = true ↔
      ∃ u, weaken t = some u ∧ checkIn (b :: Γ) u a = true)) :=
  ⟨exact_source, fun Γ t a => ⟨evaluates Γ t a, check_iff Γ t a⟩, closed_iff,
   evaluates_weaken, weaken_iff, weaken_i64, check_weaken⟩

-- Audit transitive dependencies, including any future helper lemmas.
open Lean in
run_cmd do
  for name in [``exact_source, ``total, ``no_empty, ``sound, ``complete, ``check_iff,
               ``variable_iff, ``closed_iff, ``reject_empty, ``assume_empty,
               ``weakening, ``index_limits, ``weaken_total, ``weaken_index,
               ``weaken_i64, ``weaken_iff, ``check_weaken, ``verified] do
    let axioms ← collectAxioms name
    for ax in axioms do
      if ax == ``sorryAx then throwError m!"{name} has an incomplete proof"
      throwError m!"{name} uses unexpected axiom {ax}"
    logInfo m!"{name} checked with axioms {axioms}"

end Kernel
