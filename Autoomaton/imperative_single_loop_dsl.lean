import Autoomaton.imperative_single_loop

/-! ## Imperative single-loop DSL (macros)

This file provides syntax macros for conveniently writing `Program`s from
`Autoomaton.imperative_single_loop`.

The key entrypoint is `slprog| while ... do ...`.
-/

declare_syntax_cat slImpInt
declare_syntax_cat slImpBool
declare_syntax_cat slImpStmt
declare_syntax_cat slImpProg

syntax:max num : slImpInt
syntax:max "v[" num "]" : slImpInt
syntax:max "(" slImpInt ")" : slImpInt
syntax:70 slImpInt:71 " + " slImpInt:70 : slImpInt
syntax:80 num " * " slImpInt:80 : slImpInt

syntax:max "(" slImpBool ")" : slImpBool
syntax:50 slImpInt:51 " < " slImpInt:50 : slImpBool

syntax:max "skip" : slImpStmt
syntax:max "{" slImpStmt "}" : slImpStmt
syntax:35 slImpStmt:36 " ; " slImpStmt:35 : slImpStmt
syntax:40 "v[" num "]" " := " slImpInt : slImpStmt
syntax:max "if " slImpBool " then " slImpStmt " else " slImpStmt : slImpStmt
syntax:max "if " slImpBool " then " slImpStmt : slImpStmt

syntax:max "while " slImpBool " do " slImpStmt : slImpProg

syntax "sliexpr| " slImpInt : term
syntax "slbexpr| " slImpBool : term
syntax "slstmt| " slImpStmt : term
syntax "slprog| " slImpProg : term

macro_rules
  | `(sliexpr| $n:num) => `(.literalInt (Fin.ofNat _ $n))
  | `(sliexpr| v[$n:num]) => `(.var (Fin.ofNat _ $n))
  | `(sliexpr| ($e:slImpInt)) => `(sliexpr| $e)
  | `(sliexpr| $e₁:slImpInt + $e₂:slImpInt) => `(.add (sliexpr| $e₁) (sliexpr| $e₂))
  | `(sliexpr| $k:num * $e:slImpInt) => `(.scaleConstant (Fin.ofNat _ $k) (sliexpr| $e))

macro_rules
  | `(slbexpr| ($b:slImpBool)) => `(slbexpr| $b)
  | `(slbexpr| $e₁:slImpInt < $e₂:slImpInt) => `(.lessThan (sliexpr| $e₁) (sliexpr| $e₂))

macro_rules
  | `(slstmt| skip) => `(.skip)
  | `(slstmt| {$s:slImpStmt}) => `(slstmt| $s)
  | `(slstmt| $s₁:slImpStmt ; $s₂:slImpStmt) => `(.sequence (slstmt| $s₁) (slstmt| $s₂))
  | `(slstmt| v[$x:num] := $e:slImpInt) => `(.assign (Fin.ofNat _ $x) (sliexpr| $e))
  | `(slstmt| if $c:slImpBool then $t:slImpStmt else $e:slImpStmt) =>
      `(.ifThenElse (slbexpr| $c) (slstmt| $t) (slstmt| $e))
  | `(slstmt| if $c:slImpBool then $t:slImpStmt) =>
      `(.ifThenElse (slbexpr| $c) (slstmt| $t) .skip)

macro_rules
  | `(slprog| while $c:slImpBool do $body:slImpStmt) =>
      `({ conditional := (slbexpr| $c), loopBody := (slstmt| $body) })
