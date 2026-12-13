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

structure Program where
  literals : List Arm
  guards : List Test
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

def varPrefix := chars% "        (Var(i), _) => "

def render (p : Program) : String := String.ofList (
  chars% "pub enum Term { True, False, Var(i64) }\n\n#[derive(Eq)]\npub enum Ty { Bool, Empty }\n\n" ++
  chars% "pub fn check_in(ctx: [Ty], term: Term, ty: Ty) -> bool {\n    match (term, ty) {\n" ++
  p.literals.flatMap (fun a => a.line ++ ['\n']) ++
  varPrefix ++ List.intercalate (chars% " && ") (p.guards.map Test.text) ++ chars% "\n    }\n}\n\n" ++
  chars% "pub fn check(term: Term, ty: Ty) -> bool {\n    check_in([], term, ty)\n}\n")

def source : String := include_str "../kernel/typing.jh"

-- The elaborator only proposes syntax. The kernel checks the entire file,
-- including both the results of literal arms and the order of variable tests.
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
  return Lean.toExpr (Program.mk literals guards)

set_option maxRecDepth 4096 in
theorem exact_source : render program = source := by
  -- Fail quickly on unsupported edits. Only reflexivity proves equality.
  run_tac
    unless render program == source do
      throwError "kernel/typing.jh differs from the verified syntax"
  rfl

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

-- Both public entry points refer to the same verified program.
theorem verified :
    render program = source ∧
    (∀ Γ t a, run program Γ t a = some (checkIn Γ t a) ∧
      (checkIn Γ t a = true ↔ Derives Γ t a)) ∧
    (∀ t a, check t a = true ↔ Derives [] t a) :=
  ⟨exact_source, fun Γ t a => ⟨evaluates Γ t a, check_iff Γ t a⟩, closed_iff⟩

-- Audit transitive dependencies, including any future helper lemmas.
open Lean in
run_cmd do
  for name in [``exact_source, ``total, ``no_empty, ``sound, ``complete, ``check_iff,
               ``variable_iff, ``closed_iff, ``reject_empty, ``assume_empty, ``verified] do
    let axioms ← collectAxioms name
    for ax in axioms do
      if ax == ``sorryAx then throwError m!"{name} has an incomplete proof"
      throwError m!"{name} uses unexpected axiom {ax}"
    logInfo m!"{name} checked with axioms {axioms}"

end Kernel
