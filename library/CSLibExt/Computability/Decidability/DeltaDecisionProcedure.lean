/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Degrees
public import Mathlib.Data.Rat.Encodable
public import MathlibExt.Analysis.Numerical.DeltaWeakening

/-!
# Delta-complete decision procedures for bounded real formulas

`IsDeltaComplete` specifies a procedure, not just the correctness of a single answer.
Each term is given by an oracle program for its value as a function of the whole tuple
of variables. The procedure receives the programs and the rational bounds, not the real
interpretation, a witness, or a proof that the programs compute the terms on the box.
-/

@[expose] public section

namespace Cslib.Decidability.DeltaSMT

open Encodable MathlibExt.Analysis.Numerical.DeltaWeakening

/-- **Code of a positive matrix.** Tags 0, 1 and 2 distinguish the comparisons `>`, `≥`
and `=` with zero and carry the term program. Tags 3 and 4 distinguish conjunction and
disjunction and carry the pair of subformula codes. -/
def matrixCode : PositiveFormula OracleCode → ℕ
  | .atom .positive t => Nat.pair 0 (encode t)
  | .atom .nonnegative t => Nat.pair 1 (encode t)
  | .atom .equalZero t => Nat.pair 2 (encode t)
  | .conj p q => Nat.pair 3 (Nat.pair (matrixCode p) (matrixCode q))
  | .disj p q => Nat.pair 4 (Nat.pair (matrixCode p) (matrixCode q))

/-- **Bounded existential input.** Encode the list of rational endpoint pairs in variable
order together with the matrix code. The list length gives the number of variables. -/
def problemCode {n : ℕ} (box : RationalBox n) (f : PositiveFormula OracleCode) : ℕ :=
  encode (List.ofFn (fun i => (box.lower i, box.upper i)), matrixCode f)

/-- **Computability of the terms on the box.** Each program occurring in the matrix must
compute its indicated value at every point `x` of the box. On every rational name `a` of
`x`, query `n * j + i` supplies coordinate `i` within `1 / (j + 1)`. For each precision `k`
the program must halt with a rational within `1 / (k + 1)` of its value. Both branches of
either connective must meet this condition. -/
def ComputesTermsOn {n : ℕ} (box : RationalBox n) (value : (Fin n → ℝ) → OracleCode → ℝ) :
    PositiveFormula OracleCode → Prop
  | .atom _ t =>
    ∀ x, box.Contains x → ∀ a : ℕ → ℚ,
      (∀ (j : ℕ) (i : Fin n), |(a (n * j + i.val) : ℝ) - x i| ≤ 1 / (j + 1 : ℝ)) →
      ∀ k : ℕ, ∃ q : ℚ, encode q ∈ oracleEval (fun j => some (encode (a j))) t k ∧
        |(q : ℝ) - value x t| ≤ 1 / (k + 1 : ℝ)
  | .conj p q | .disj p q => ComputesTermsOn box value p ∧ ComputesTermsOn box value q

/-- **Delta-complete decision procedure.** For a fixed positive rational `δ`, the partial
recursive procedure must halt on every bounded existential input whose term programs are
total and correct on its closed rational box. It may return `false` (unsat) only if the original
formula is unsatisfiable, and `true` (δ-sat) only if the weakened formula is satisfiable in the
same box. Weakening changes `> 0` and `≥ 0` to `> -δ` and `≥ -δ`, and `t = 0` to `|t| ≤ δ`.
Both answers are allowed when the original is unsatisfiable but the weakening is satisfiable.
No termination or correctness condition is imposed on other inputs.

Source: S. Gao, J. Avigad and E. M. Clarke, *δ-Complete Decision Procedures for Satisfiability
over the Reals*, LNAI 7364, 2012, Definition 2.5, Lemma 2.1, Definitions 3.1 and 3.2 and
Proposition 3.1 (not read; unverified). -/
def IsDeltaComplete (δ : ℚ) (run : ℕ →. Bool) : Prop :=
  0 < δ ∧ Partrec run ∧
    ∀ (n : ℕ) (box : RationalBox n) (f : PositiveFormula OracleCode)
      (value : (Fin n → ℝ) → OracleCode → ℝ), ComputesTermsOn box value f →
        ∃ b ∈ run (problemCode box f), (if b then Answer.deltaSat else Answer.unsat).Correct
          f box value δ

end Cslib.Decidability.DeltaSMT
