/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Pairing
public import MathlibExt.ModelTheory.GroupLanguage

@[expose] public section

namespace FirstOrder.Language

/-- **Gödel code of a group sentence.** Write $P(a,b)$ for the square pairing of natural
numbers. A bound variable of index $i$ has code $4i$, and the group identity has code $1$.
For terms of codes $s,t$, inversion has code $4s+2$ and multiplication has code
$4P(s,t)+3$. Falsity has code $0$, and equality of terms of codes $s,t$ has code
$4P(s,t)+1$. For formulas of codes $p,q$, their implication has code $4P(p,q)+2$,
and universal quantification of the formula of code $p$ has code $4p+3$. -/
def sentenceCode (σ : groupLanguage.Sentence) : ℕ :=
  let rec termCode {n : ℕ} : groupLanguage.Term (Empty ⊕ Fin n) → ℕ
    | .var (.inl v) => nomatch v
    | .var (.inr i) => 4 * i.val
    | .func GroupFunction.one _ => 1
    | .func GroupFunction.inv ts => 4 * termCode (ts 0) + 2
    | .func GroupFunction.mul ts => 4 * Nat.pair (termCode (ts 0)) (termCode (ts 1)) + 3
  let rec formulaCode : {n : ℕ} → groupLanguage.BoundedFormula Empty n → ℕ
    | _, .falsum => 0
    | _, .equal s t => 4 * Nat.pair (termCode s) (termCode t) + 1
    | _, .rel r _ => nomatch r
    | _, .imp p q => 4 * Nat.pair (formulaCode p) (formulaCode q) + 2
    | _, .all p => 4 * formulaCode p + 3
  formulaCode σ

end FirstOrder.Language
