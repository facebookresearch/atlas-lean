/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressionsDefs

/-!
# Oracle 3-SAT: definitions

An instance of Oracle 3-SAT is a triple `(r, m, ψ)` of natural numbers `r` and `m` and a Boolean
formula `ψ` on the `r + 3 m + 3` variables `z, i₁, i₂, i₃, b₁, b₂, b₃`, where `z` has `r` bits,
each `iⱼ` has `m` bits and each `bⱼ` is one bit. The instance is satisfiable when some Boolean
oracle `A : {0,1}^m → {0,1}` makes `ψ(z, i₁, i₂, i₃, A(i₁), A(i₂), A(i₃))` true for every `z` and
all `i₁, i₂, i₃` (`OracleThreeSatFeasible`); `oracleThreeSatDec` is the decision problem.

The formula is spelled as in
`MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressions`: a postfix token list
read by `parse` into a `BoolExpr`, whose variables are natural numbers and whose connectives are
any of the 16 binary connectives, so every Boolean formula has such a spelling. The variables are
numbered `z = (0, …, r - 1)`, then `i₁`, `i₂` and `i₃` in blocks of `m`, then `b₁, b₂, b₃` as
`r + 3 m`, `r + 3 m + 1` and `r + 3 m + 2` (`oracleAssign`). An instance is well formed when its
tokens spell a formula, every connective code is below `16` and every variable is below
`r + 3 m + 3` (`WellFormed`). As for Succinct 3SAT
(`MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.succinctThreeSatDec`), the
size parameters are natural numbers and the instance is decoded from a bitstring with the
repository's canonical `MetaMathlibExt.BitstringEncoding`; undecodable bitstrings and bitstrings
decoding to malformed instances are no-instances.

Source: L. Babai, L. Fortnow and C. Lund, "Non-deterministic exponential time has two-prover
interactive protocols", Computational Complexity 1(1) (1991), 3–40, Section 4.2, Definition 4.1
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete

open MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressions

/-- **Oracle 3-SAT instances.** A triple `(r, m, toks)` of the numbers `r` and `m` and a raw
postfix token list, read as a Boolean formula on `r + 3 m + 3` variables. -/
abbrev OracleThreeSatInstance := ℕ × ℕ × List (ℕ × ℕ)

/-- **The assignment read by the formula.** For an oracle `A : (Fin m → Bool) → Bool`, a clause
index `z : Fin r → Bool` and variable indices `i₁, i₂, i₃ : Fin m → Bool`, variable `v` gets the
value `z v` for `v < r`, bit `v - r - (j - 1) m` of `iⱼ` for `r + (j - 1) m ≤ v < r + j m`
(`j = 1, 2, 3`), `A(iⱼ)` for `v = r + 3 m + (j - 1)`, and `false` beyond. -/
def oracleAssign (r m : ℕ) (A : (Fin m → Bool) → Bool) (z : Fin r → Bool)
    (i₁ i₂ i₃ : Fin m → Bool) (v : ℕ) : Bool :=
  if h : v < r then z ⟨v, h⟩
  else if h₁ : v - r < m then i₁ ⟨v - r, h₁⟩
  else if h₂ : v - r - m < m then i₂ ⟨v - r - m, h₂⟩
  else if h₃ : v - r - 2 * m < m then i₃ ⟨v - r - 2 * m, h₃⟩
  else if v - r - 3 * m = 0 then A i₁
  else if v - r - 3 * m = 1 then A i₂
  else if v - r - 3 * m = 2 then A i₃
  else false

/-- **Well-formed instances.** The tokens spell a formula, every connective code is below `16`,
and every variable of the formula is below `r + 3 m + 3`. -/
def WellFormed (i : OracleThreeSatInstance) : Prop :=
  (parse i.2.2).isSome ∧ (∀ t ∈ i.2.2, t.1 = 1 → t.2 < 16) ∧
    ∀ t ∈ i.2.2, t.1 = 0 → t.2 < i.1 + 3 * i.2.1 + 3

/-- **Satisfiable instances.** Some oracle `A : (Fin m → Bool) → Bool` makes the formula true at
`(z, i₁, i₂, i₃, A(i₁), A(i₂), A(i₃))` for every `z : Fin r → Bool` and all
`i₁, i₂, i₃ : Fin m → Bool`. -/
def OracleThreeSatFeasible (i : OracleThreeSatInstance) : Prop :=
  ∃ ψ, parse i.2.2 = some ψ ∧ ∃ A : (Fin i.2.1 → Bool) → Bool,
    ∀ (z : Fin i.1 → Bool) (i₁ i₂ i₃ : Fin i.2.1 → Bool),
      ψ.eval (oracleAssign i.1 i.2.1 A z i₁ i₂ i₃) = true

open Classical in
/-- **Oracle 3-SAT** as a decision problem over bitstrings: a bitstring is accepted exactly when
it decodes to a well-formed satisfiable instance. -/
noncomputable def oracleThreeSatDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := OracleThreeSatInstance) x with
  | some i => decide (WellFormed i ∧ OracleThreeSatFeasible i)
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.OracleThreeSATNEXPComplete
