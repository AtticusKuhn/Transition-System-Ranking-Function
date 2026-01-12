import Autoomaton.Buchi
import Mathlib.Data.Vector.Basic

/-
Note that we can add and scale variables, but we do not multiply a variable
by a variable, because our technique relies on piecewise-linear functions.
-/

/-- The (very small) type language for imperative expressions. -/
inductive Typ : Type where
  | bool
  | int
  | unit
  deriving DecidableEq, Repr

/-- Expressions over `vars` integer variables. -/
inductive Expression (bound : Nat) (vars : Nat) : Typ → Type where
  | var : Fin vars → Expression bound vars .int
  | literalInt : Fin bound → Expression bound vars .int
  | add : Expression bound vars .int → Expression bound vars .int → Expression bound vars .int
  | scaleConstant : Fin bound → Expression bound vars .int → Expression bound vars .int
  | lessThan : Expression bound vars .int → Expression bound vars .int → Expression bound vars .bool
  | ifThenElse {T : Typ} : Expression bound vars .bool → Expression bound vars T →  Expression bound vars T → Expression bound vars T
  | skip : Expression  bound vars .unit
  | assign : Fin vars → Expression  bound vars .int → Expression bound  vars .unit
  | sequence {T : Typ} : Expression bound vars T →  Expression bound vars T → Expression bound vars T
  deriving DecidableEq, Repr


-- inductive Statement (bound : Nat)  (vars : Nat) : Type where
--   | ifThenElse : Expression bound vars .bool → Statement bound vars →  Statement bound vars → Statement bound vars
--   | skip : Statement  bound vars
--   | assign : Fin vars → Expression  bound vars .int → Statement bound  vars
--   | sequence : Statement bound  vars →  Statement bound vars → Statement bound vars
--   deriving DecidableEq, Repr

/-- Program states consist of the current statement and the current store. -/
inductive ProgramState (bound vars : Nat) : Type where
  | variableValues : List.Vector (Fin bound) vars → ProgramState bound vars
  | halt : ProgramState bound vars
  deriving DecidableEq

@[simp, reducible]
def denoteType  (t : Typ) : Nat → Type := match t with
  | .bool => fun _ => Bool
  | .int => Fin
  | .unit => fun _ => Unit

-- @[simp, reducible]
-- def denoteExpr {B N : Nat} {t : Typ} (s : Expression B N t) : List.Vector (Fin B) N → denoteType t B
--   := fun vars =>
--     match s with
--       | .var v => vars.get v
--       | .literalInt i => i
--       | .add a b => (denoteExpr a vars) + (denoteExpr b vars)
--       | .scaleConstant s v => s * (denoteExpr v vars)
--       | .lessThan a b => (denoteExpr a vars) < (denoteExpr b vars)


def getVar {B N : Nat} (v : Fin N) : ReaderM (List.Vector (Fin B) N) (Fin B)
  := fun vars => vars.get v

@[simp, reducible]
def getVar2 {B N : Nat} (v : Fin N) : StateM (List.Vector (Fin B) N) (Fin B)
  := fun vars => (vars.get v, vars)

@[simp, reducible]
def setVar {B N : Nat} (var : Fin N) (val : Fin B) : StateM (List.Vector (Fin B) N) Unit
  := fun vars => ((), vars.set var val)

-- @[simp, reducible]
-- def denoteExpr2 {B N : Nat} {t : Typ} (s : Expression B N t) : ReaderM (List.Vector (Fin B) N) (denoteType t B) := do
--   match s with
--     | .var v => getVar v
--     | .literalInt i => return i
--     | .add a b => denoteExpr a + denoteExpr b
--     | .scaleConstant s v =>
--       return s * (← denoteExpr v)
--     | .lessThan a b =>
--       return (← denoteExpr a) < (←  denoteExpr b)

instance readstate {T : Type} :  MonadLiftT (ReaderM T) (StateM T) where
  monadLift := fun r => fun s => (r s, s)

@[simp, reducible]
def denoteStatement2 {B N : Nat} {T : Typ} (s : Expression B N T) : StateM (List.Vector (Fin B) N) (denoteType T B)  := do
  match s with
    | .ifThenElse b t f =>
      let br : Bool ← denoteStatement2 b
      if br then denoteStatement2 t else denoteStatement2 f
    | .skip => return
    | .assign var val => setVar var (← denoteStatement2 val)
    | .sequence fst snd => denoteStatement2 fst *> denoteStatement2 snd
    | .var v => getVar2 v
    | .literalInt i => return i
    | .add a b =>
      let x: Fin B ← denoteStatement2 a
      let y: Fin B ← denoteStatement2 b
      return x + y
    | .scaleConstant s v =>
      return s * (← denoteStatement2 v)
    | .lessThan a b =>
      return (← denoteStatement2 a) < (←  denoteStatement2 b)

-- @[simp, reducible]
-- def denoteStatement {B N : Nat} (s : Statement  B N) :  List.Vector (Fin B) N →  List.Vector (Fin B) N :=
--   match s with
--     | .ifThenElse b t f => fun vars => if denoteExpr b vars then denoteStatement t vars else denoteStatement f vars
--     | .skip => id
--     | .assign var val => fun vars => vars.set var (denoteExpr val vars)
--     | .sequence fst snd => denoteStatement snd ∘ denoteStatement fst

/-- Program states consist of the current statement and the current store. -/
structure Program (bound : Nat) (vars : Nat) : Type where
  conditional : Expression bound vars Typ.bool
  loopBody : Expression bound vars .unit
  deriving DecidableEq

inductive transitions {bound vars : Nat} (p : Program bound vars) : ProgramState bound vars → ProgramState bound vars → Prop where
  | halt : transitions p .halt .halt
  | condFalse : (v : List.Vector (Fin bound) vars ) → !((denoteStatement2 p.conditional v).1)  →  transitions p (.variableValues v) .halt
  | condTrue : (v : List.Vector (Fin bound) vars ) → (denoteStatement2 p.conditional v).1  →  transitions p (.variableValues v) (.variableValues (denoteStatement2 p.loopBody v).2)

@[simp, reducible]
def StatementToAutomaton {bound vars : Nat} (p : Program  bound vars) : Automaton (ProgramState bound vars) where
  R := transitions p
  I := fun _s => True
  F := fun p  => p ≠ .halt

theorem transition_from_false {bound vars : Nat} {p : Program bound vars} {s : ProgramState bound vars} (t : transitions p .halt s) : s = .halt := by
  rcases t
  rfl

instance finite_state {m n : Nat}: Finite (ProgramState m n) := by
  sorry
