import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

namespace Kernel

inductive Term where
  | tru
  | fls
  deriving DecidableEq, Lean.ToExpr

inductive Ty where
  | bool
  | empty
  deriving DecidableEq, Lean.ToExpr

-- The specification has no reference to the decision procedure.
inductive Derives : Term → Ty → Prop where
  | tru : Derives .tru .bool
  | fls : Derives .fls .bool

theorem no_empty (t : Term) : ¬Derives t .empty := by
  intro d
  cases d

-- A closed, unguarded arm of the Jihoo match. The order is significant.
structure Arm where
  term : Term
  ty : Ty
  result : Bool
  deriving Lean.ToExpr

def Arm.line (a : Arm) : String :=
  let t := match a.term with | .tru => "True" | .fls => "False"
  let ty := match a.ty with | .bool => "Bool" | .empty => "Empty"
  "        (" ++ t ++ ", " ++ ty ++ ") => " ++ (if a.result then "true" else "false")

def render (arms : List Arm) : String :=
  "pub enum Term { True, False }\npub enum Ty { Bool, Empty }\n\n" ++
  "pub fn check(term: Term, ty: Ty) -> bool {\n    match (term, ty) {\n" ++
  String.join (arms.map fun a => a.line ++ "\n") ++ "    }\n}\n"

def source : String := include_str "../kernel/typing.jh"

-- The elaborator only proposes syntax. Both answers are candidates for
-- every pattern. The kernel must check the entire file against that syntax.
def arms : List Arm := by_elab
  let possible : List Arm :=
    [Term.tru, .fls].flatMap fun t =>
      [Ty.bool, .empty].flatMap fun a =>
        [false, true].map fun b => ⟨t, a, b⟩
  let found := (source.splitOn "\n").filterMap fun line =>
    possible.find? fun a => a.line == line
  return Lean.toExpr found

set_option maxRecDepth 4096 in
theorem exact_source : render arms = source := by decide +kernel

-- The first matching arm supplies the answer. A missing arm has no result.
def run (program : List Arm) (t : Term) (a : Ty) : Option Bool :=
  program.findSome? fun arm =>
    if arm.term = t ∧ arm.ty = a then some arm.result else none

theorem total (t : Term) (a : Ty) : (run arms t a).isSome := by
  cases t <;> cases a <;> rfl

def check (t : Term) (a : Ty) : Bool :=
  (run arms t a).get (total t a)

theorem sound (t : Term) (a : Ty) (h : check t a = true) : Derives t a := by
  cases a with
  | bool => cases t <;> constructor
  | empty => cases t <;> contradiction

theorem complete {t : Term} {a : Ty} (d : Derives t a) : check t a = true := by
  cases d <;> rfl

theorem check_iff (t : Term) (a : Ty) : check t a = true ↔ Derives t a :=
  ⟨sound t a, complete⟩

theorem reject_empty (t : Term) : check t .empty = false :=
  Bool.eq_false_iff.mpr fun h => no_empty t (sound t .empty h)

-- Tie source, evaluation and the judgment together in one statement.
theorem verified :
    render arms = source ∧
    ∀ t a, run arms t a = some (check t a) ∧ (check t a = true ↔ Derives t a) :=
  ⟨exact_source, fun t a => ⟨(Option.some_get (total t a)).symm, check_iff t a⟩⟩

-- Audit transitive dependencies, including any future helper lemmas.
open Lean in
run_cmd do
  for name in [``exact_source, ``total, ``no_empty, ``sound, ``complete, ``check_iff,
               ``reject_empty, ``verified] do
    let axioms ← collectAxioms name
    for ax in axioms do
      if ax == ``sorryAx then throwError m!"{name} has an incomplete proof"
      unless (name == ``exact_source || name == ``verified) && ax == ``propext do
        throwError m!"{name} uses unexpected axiom {ax}"
    logInfo m!"{name} checked with axioms {axioms}"

end Kernel
