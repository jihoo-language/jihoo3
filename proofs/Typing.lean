import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

namespace Kernel

/-! ## Typing and structural rules -/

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

theorem Lookup.read (d : Lookup Γ n a) : ∃ h : n < Γ.length, Γ[n] = a := by
  induction d with
  | here => exact ⟨Nat.zero_lt_succ _, rfl⟩
  | there _ ih =>
    obtain ⟨h, eq⟩ := ih
    exact ⟨Nat.succ_lt_succ h, eq⟩

theorem Derives.unique (d : Derives Γ t a) (other : Derives Γ t b) : a = b := by
  cases d with
  | tru | fls => cases other <;> rfl
  | var h =>
    cases other with
    | var k =>
      obtain ⟨_, x⟩ := h.read
      obtain ⟨_, y⟩ := k.read
      exact x.symm.trans y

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

-- Only Var(0) uses the replacement. Its index must be nonnegative.
-- Scope and type are checked separately in the smaller context.
def NonnegativeIndex : Term → Prop
  | .tru | .fls | .var (.ofNat _) => True
  | .var (.negSucc _) => False

inductive Subst : Term → Term → Term → Prop where
  | head : NonnegativeIndex r → Subst (.var (.ofNat 0)) r r
  | shifted : Shift u t → Subst t r u

theorem substitution (body : Derives (a :: Γ) t b) (arg : Derives Γ r a) :
    ∃ u, Subst t r u ∧ Derives Γ u b := by
  cases body with
  | tru => exact ⟨_, .shifted .tru, .tru⟩
  | fls => exact ⟨_, .shifted .fls, .fls⟩
  | var h =>
    cases h with
    | here => exact ⟨r, .head (by cases arg <;> exact True.intro), arg⟩
    | there tail => exact ⟨_, .shifted .var, .var tail⟩

-- The reverse implication for substitution at zero needs uniqueness of types.
theorem Subst.reflect (s : Subst t r u) (arg : Derives Γ r a)
    (d : Derives Γ u b) : Derives (a :: Γ) t b := by
  cases s with
  | head _ =>
    cases arg.unique d
    exact .var .here
  | shifted old =>
    cases old with
    | tru | fls => cases d <;> constructor
    | var =>
      cases d with
      | var h => exact .var (.there h)

/-! ## Signed indices and the Jihoo source -/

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

inductive Argument where
  | original
  | replacement
  deriving Lean.ToExpr

inductive ZeroTest where
  | negative
  | positive
  | nonzero
  deriving Lean.ToExpr

structure SubstCode where
  rejectReplacement : ZeroTest
  atZero : Argument
  lowerIndex : ZeroTest
  decrement : Nat
  deriving Lean.ToExpr

structure Program where
  literals : List Arm
  guards : List Test
  shiftGuards : List ShiftTest
  increment : Nat
  subst : SubstCode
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

def Argument.text : Argument → List Char
  | .original => chars% "term"
  | .replacement => chars% "replacement"

def ZeroTest.text : ZeroTest → List Char
  | .negative => chars% "i < 0"
  | .positive => chars% "i > 0"
  | .nonzero => chars% "i != 0"

def rejectPrefix := chars% "        (Var(0), Var(i)) if "
def headPrefix := chars% "        (Var(0), _) => Some("
def tailPrefix := chars% "        (Var(i), _) if "
def tailResult := chars% " => Some(Term.Var(i - "

def SubstCode.render (p : SubstCode) : List Char :=
  chars% "pub fn substitute(term: Term, replacement: Term) -> Option(Term) {\n" ++
  chars% "    match (term, replacement) {\n        (True, _) | (False, _) => Some(term)\n" ++
  rejectPrefix ++ p.rejectReplacement.text ++ chars% " => None\n" ++
  headPrefix ++ p.atZero.text ++ chars% ")\n" ++
  tailPrefix ++ p.lowerIndex.text ++ tailResult ++ Nat.toDigits 10 p.decrement ++
  chars% "))\n        _ => None\n    }\n}\n"

def parseSubst (lines : List String) : Option SubstCode := do
  let tests := [ZeroTest.negative, .positive, .nonzero]
  let reject ← tests.find? fun g =>
    lines.contains (String.ofList (rejectPrefix ++ g.text ++ chars% " => None"))
  let arg ← [Argument.original, .replacement].find? fun a =>
    lines.contains (String.ofList (headPrefix ++ a.text ++ [')']))
  lines.findSome? fun line => do
    let body ← line.dropPrefix? (String.ofList tailPrefix)
    let [guard, result] := body.toString.splitOn (String.ofList tailResult) | none
    let lower ← tests.find? fun g => g.text == guard.toList
    let amount ← (← result.dropSuffix? "))").toNat?
    return ⟨reject, arg, lower, amount⟩

def render (p : Program) : String := String.ofList (
  chars% "pub enum Term { True, False, Var(i64) }\n\n#[derive(Eq)]\npub enum Ty { Bool, Empty }\n\n" ++
  chars% "pub fn check_in(ctx: [Ty], term: Term, ty: Ty) -> bool {\n    match (term, ty) {\n" ++
  p.literals.flatMap (fun a => a.line ++ ['\n']) ++
  varPrefix ++ List.intercalate (chars% " && ") (p.guards.map Test.text) ++ chars% "\n    }\n}\n\n" ++
  chars% "pub fn check(term: Term, ty: Ty) -> bool {\n    check_in([], term, ty)\n}\n\n" ++
  chars% "pub fn weaken(term: Term) -> Option(Term) {\n    match term {\n" ++
  chars% "        True | False => Some(term)\n" ++
  shiftPrefix ++ List.intercalate (chars% " && ") (p.shiftGuards.map ShiftTest.text) ++
  shiftResult ++ Nat.toDigits 10 p.increment ++ chars% "))\n        Var(_) => None\n    }\n}\n\n" ++
  p.subst.render)

def source : String := include_str "../kernel/typing.jh"

-- The elaborator proposes the guard sequences, literal answers, substitution
-- operands and decimal constants. The kernel checks the entire rendering.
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
  let some subst := parseSubst lines | throwError "unsupported substitution in kernel/typing.jh"
  return Lean.toExpr (Program.mk literals guards checks amount subst)

set_option maxRecDepth 4096 in
theorem exact_source : render program = source := by
  run_tac
    unless render program == source do
      throwError "kernel/typing.jh differs from the verified syntax"
    -- Submit Eq.refl source directly. The kernel checks definitional equality
    -- once, without the elaborator also reducing the entire rendering.
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``source))

/-! ## Evaluating the checker -/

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

/-! ## Evaluating weakening -/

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

/-! ## Evaluating substitution -/

def ZeroTest.eval (i : Int) : ZeroTest → Bool
  | .negative => !(decide (0 ≤ i))
  | .positive => !(decide (i ≤ 0))
  | .nonzero => decide (i ≠ 0)

-- Only the head case inspects the replacement. The variable at zero is
-- handled before any subtraction, as in the ordered Jihoo match.
def runSubstitute (p : SubstCode) (t r : Term) : Option (Option Term) :=
  let lower := fun i =>
    if p.lowerIndex.eval i then checkedVar (i - Int.ofNat p.decrement) else some none
  match t with
  | .tru | .fls => some (some t)
  | .var (.ofNat 0) =>
    let arg := match p.atZero with | .original => t | .replacement => r
    match r with
    | .var j => some (if p.rejectReplacement.eval j then none else some arg)
    | .tru | .fls => some (some arg)
  | .var (.ofNat (n + 1)) => lower (.ofNat (n + 1))
  | .var (.negSucc k) => lower (.negSucc k)

private theorem minus_one (n : Nat) : Int.ofNat (n + 1) - Int.ofNat 1 = Int.ofNat n := by
  change Int.subNatNat (n + 1) 1 = _
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.zero_sub]
  rfl

theorem substitute_index (n : Nat) (r : Term) (h : n + 1 ≤ maxI64) :
    runSubstitute program.subst (.var (.ofNat (n + 1))) r = some (some (.var (.ofNat n))) := by
  change checkedVar (Int.ofNat (n + 1) - Int.ofNat program.subst.decrement) = _
  have step : program.subst.decrement = 1 := by decide
  rw [step, minus_one]
  exact ite_eq_left (Nat.le_of_succ_le h)

theorem substitute_total (t r : Term) (ht : Fits t) :
    (runSubstitute program.subst t r).isSome := by
  cases t with
  | tru | fls => rfl
  | var i =>
    cases i with
    | negSucc _ => rfl
    | ofNat n =>
      cases n with
      | zero => cases r <;> rfl
      | succ n =>
        rw [substitute_index n r ht]
        rfl

def substitute (t r : Term) (ht : Fits t) : Option Term :=
  (runSubstitute program.subst t r).get (substitute_total t r ht)

theorem evaluates_substitute (t r : Term) (ht : Fits t) :
    runSubstitute program.subst t r = some (substitute t r ht) :=
  (Option.some_get (substitute_total t r ht)).symm

theorem substitute_iff (t r u : Term) (ht : Fits t) :
    substitute t r ht = some u ↔ Subst t r u := by
  constructor
  · intro h
    cases t with
    | tru =>
      cases h
      exact .shifted .tru
    | fls =>
      cases h
      exact .shifted .fls
    | var i =>
      cases i with
      | negSucc _ => cases h
      | ofNat n =>
        cases n with
        | zero =>
          cases r with
          | tru | fls => cases h <;> exact .head True.intro
          | var j =>
            cases j with
            | negSucc _ => cases h
            | ofNat _ => cases h <;> exact .head True.intro
        | succ n =>
          have eq := (evaluates_substitute _ r ht).trans (congrArg some h)
          rw [substitute_index n r ht] at eq
          cases eq
          exact .shifted .var
  · intro s
    cases s with
    | head valid =>
      cases r with
      | tru | fls => rfl
      | var j =>
        cases j with
        | negSucc _ => cases valid
        | ofNat _ => rfl
    | shifted old =>
      cases old with
      | tru | fls => rfl
      | var =>
        exact Option.some.inj ((evaluates_substitute _ r ht).symm.trans (substitute_index _ r ht))

theorem check_substitute (Γ : Context) (a b : Ty) (t r : Term) (ht : Fits t)
    (arg : checkIn Γ r a = true) :
    checkIn (a :: Γ) t b = true ↔
      ∃ u, substitute t r ht = some u ∧ checkIn Γ u b = true := by
  have replacement := (check_iff _ _ _).mp arg
  constructor
  · intro h
    obtain ⟨u, s, d⟩ := substitution ((check_iff _ _ _).mp h) replacement
    exact ⟨u, (substitute_iff _ _ _ ht).mpr s, (check_iff _ _ _).mpr d⟩
  · rintro ⟨u, h, accept⟩
    have s := (substitute_iff _ _ _ ht).mp h
    exact (check_iff _ _ _).mpr (s.reflect replacement ((check_iff _ _ _).mp accept))

theorem substitute_weaken (r : Term) (h : weaken t = some u) :
    runSubstitute program.subst u r = some (some t) := by
  obtain ⟨s, fit⟩ := (weaken_iff t u).mp h
  rw [evaluates_substitute u r fit, (substitute_iff u r t fit).mpr (.shifted s)]

theorem substitute_fits (ht : Fits t) (hr : Fits r) (h : substitute t r ht = some u) : Fits u := by
  cases (substitute_iff _ _ _ ht).mp h with
  | head _ => exact hr
  | shifted s =>
    cases s with
    | tru | fls => exact True.intro
    | var => exact Nat.le_of_succ_le ht

-- BitVec subtraction encodes x - 1 as (2^64 - 1 + x) modulo 2^64.
-- Prove this single reduction directly to keep the axiom audit empty.
private theorem cancel_word (m n : Nat) : m + n - m = n := by
  induction m with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ m ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem drop_modulus {m n : Nat} (lt : n < m) : (m + n) % m = n := by
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m =>
    have le : m + 1 ≤ (m + n).succ := Nat.succ_le_succ (Nat.le_add_right _ _)
    have sub : (m + n).succ - (m + 1) = n := (Nat.succ_sub_succ_eq_sub _ _).trans (cancel_word m n)
    rw [Nat.succ_add]
    change (if m + 1 ≤ (m + n).succ then Nat.modCore _ _ else _) = n
    rw [ite_eq_left le]
    unfold Nat.modCore
    rw [dite_eq_left (Nat.zero_lt_succ _), Nat.modCore.go.eq_1, dite_eq_left le]
    rw [Nat.modCore.go.eq_1, dite_eq_right (Nat.not_le_of_gt (sub.symm ▸ lt))]
    exact sub

private theorem int64_prev (h : n + 1 ≤ maxI64) :
    (Int64.ofNat (n + 1) - 1).toInt = Int.ofNat n := by
  have value : (Int64.ofNat (n + 1) - 1).toBitVec.toNat = n := by
    change (2 ^ 64 - 1 + ((n + 1) % 2 ^ 64)) % 2 ^ 64 = n
    rw [word_of_small h, Nat.add_succ, ← Nat.succ_add]
    exact drop_modulus (Nat.lt_trans (Nat.lt_of_succ_le h) (by decide : maxI64 < 2 ^ 64))
  have sign : 2 * n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le h)) (by decide)
  unfold Int64.toInt BitVec.toInt
  rw [value, ite_eq_left sign]
  rfl

theorem substitute_i64 (n : Nat) (r : Term) (h : n + 1 ≤ maxI64) :
    substitute (.var (.ofNat (n + 1))) r h = some (.var ((Int64.ofNat (n + 1) - 1).toInt)) := by
  rw [int64_prev h]
  exact (substitute_iff _ _ _ _).mpr (.shifted .var)

/-! ## Combined result and axiom audit -/

theorem verified :
    render program = source ∧
    (∀ Γ t a, run program Γ t a = some (checkIn Γ t a) ∧
      (checkIn Γ t a = true ↔ Derives Γ t a)) ∧
    (∀ t a, check t a = true ↔ Derives [] t a) ∧
    (∀ t, runWeaken program t = some (weaken t)) ∧
    (∀ t u, weaken t = some u ↔ Shift t u ∧ Fits u) ∧
    (∀ n, n < maxI64 → weaken (.var (.ofNat n)) = some (.var ((Int64.ofNat n + 1).toInt))) ∧
    (∀ Γ b t a, Γ.length < maxI64 → (checkIn Γ t a = true ↔
      ∃ u, weaken t = some u ∧ checkIn (b :: Γ) u a = true)) ∧
    (∀ t r ht, runSubstitute program.subst t r = some (substitute t r ht)) ∧
    (∀ t r u ht, substitute t r ht = some u ↔ Subst t r u) ∧
    (∀ t r u ht, Fits r → substitute t r ht = some u → Fits u) ∧
    (∀ n r (h : n + 1 ≤ maxI64), substitute (.var (.ofNat (n + 1))) r h =
      some (.var ((Int64.ofNat (n + 1) - 1).toInt))) ∧
    (∀ Γ a b t r ht, checkIn Γ r a = true → (checkIn (a :: Γ) t b = true ↔
      ∃ u, substitute t r ht = some u ∧ checkIn Γ u b = true)) ∧
    (∀ t u r, weaken t = some u → runSubstitute program.subst u r = some (some t)) :=
  ⟨exact_source, fun Γ t a => ⟨evaluates Γ t a, check_iff Γ t a⟩, closed_iff,
   evaluates_weaken, weaken_iff, weaken_i64, check_weaken, evaluates_substitute,
   substitute_iff, fun _ _ _ => substitute_fits, substitute_i64, check_substitute,
   fun _ _ => substitute_weaken⟩

-- Audit transitive dependencies, including any future helper lemmas.
open Lean in
run_cmd do
  for name in [``exact_source, ``total, ``no_empty, ``sound, ``complete, ``check_iff,
               ``variable_iff, ``closed_iff, ``reject_empty, ``assume_empty,
               ``weakening, ``index_limits, ``weaken_total, ``weaken_index,
               ``weaken_i64, ``weaken_iff, ``check_weaken, ``substitution,
               ``substitute_index, ``substitute_total, ``substitute_iff, ``substitute_fits,
               ``substitute_i64, ``check_substitute, ``substitute_weaken, ``verified] do
    let axioms ← collectAxioms name
    for ax in axioms do
      if ax == ``sorryAx then throwError m!"{name} has an incomplete proof"
      throwError m!"{name} uses unexpected axiom {ax}"
    logInfo m!"{name} checked with axioms {axioms}"

end Kernel
