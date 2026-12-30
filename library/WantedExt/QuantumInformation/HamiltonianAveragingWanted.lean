/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import PhyslibExt.Quantum.FiniteState

/-!
# Shot counts for Hamiltonian averaging

The sampling law concerns positive integer counts. The optimisation uses only the terms
that contribute to the variance and allows their counts to be positive real numbers.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Quantum.FiniteState

/-- **Optimal shot allocation for Hamiltonian averaging.** The ATLAS roadmap attributes the
allocation rule to Rubin, Babbush and McClean. For a unit state and a real linear combination
of Hermitian involutions, write `m i` for the expectation of term `i` and `σ i = √(1 - m i ^ 2)`.
Take a positive number of independent measurable ±1 shots with mean `m i` per term, with
mutually independent sample means. A shot has variance `σ i ^ 2` and its term's sample mean
has variance `σ i ^ 2 / N i`. The weighted sum of the means is unbiased for the energy
and has variance `∑ i, w i ^ 2 * σ i ^ 2 / N i`. Each shot of a nonzero-weight term with
zero standard deviation gives its expectation almost surely.

On the nonempty set `I` where `w i * σ i ≠ 0`, put `S = ∑ i ∈ I, |w i| * σ i`. For `ε > 0`,
the least total of positive real counts with variance at most `ε ^ 2` is `S ^ 2 / ε ^ 2`,
at most `(∑ i, |w i|) ^ 2 / ε ^ 2`. Only `|w i| * σ i * S / ε ^ 2` attains it on `I`.
Rounding each such count up preserves feasibility and adds at most `I.card` shots.

Source: [N. C. Rubin, R. Babbush and J. McClean, *Application of fermionic marginal constraints
to hybrid quantum algorithms* (arXiv:1801.03524v2, §IV.A,
Eqs. (42)–(49))][rubin2018marginal] (not read; unverified). -/
theorem_wanted optimal_shot_allocation {n L : ℕ} (ψ : EuclideanSpace ℂ (Fin n))
    (hψ : IsNormalized ψ) (A : Fin L → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hSq : ∀ i, A i ^ 2 = 1) (w : Fin L → ℝ) :
    let m := fun i => expectationValue (A i) ψ
    let σ := fun i => Real.sqrt (1 - m i ^ 2)
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Fin L → ℕ) (X : (i : Fin L) → Fin (N i) → Ω → ℝ),
      let avg := fun i ω => (∑ j, X i j ω) / (N i : ℝ)
      let energy := fun ω => ∑ i, w i * avg i ω
      (∀ i, 0 < N i) →
      (∀ i j, Measurable (X i j)) →
      (∀ i j, ∀ᵐ ω ∂P, X i j ω = 1 ∨ X i j ω = -1) →
      (∀ i j, (∫ ω, X i j ω ∂P) = m i) →
      (∀ i, iIndepFun (X i) P) → iIndepFun avg P →
      (∀ i j, variance (X i j) P = σ i ^ 2) ∧
      (∀ i, variance (avg i) P = σ i ^ 2 / (N i : ℝ)) ∧
      (∫ ω, energy ω ∂P) = expectationValue (∑ i, (w i : ℂ) • A i) ψ ∧
      variance energy P = ∑ i, w i ^ 2 * σ i ^ 2 / (N i : ℝ) ∧
      (∀ i, w i ≠ 0 → σ i = 0 → ∀ j, ∀ᵐ ω ∂P, X i j ω = m i)) ∧
    (let I := Finset.univ.filter fun i => w i * σ i ≠ 0
     let S := ∑ i ∈ I, |w i| * σ i
     I.Nonempty → ∀ ε : ℝ, 0 < ε →
       let feasible := fun M : Fin L → ℝ =>
         (∀ i ∈ I, 0 < M i) ∧ (∑ i ∈ I, w i ^ 2 * σ i ^ 2 / M i) ≤ ε ^ 2
       let opt := fun i => |w i| * σ i * S / ε ^ 2
       let rounded := fun i => (⌈opt i⌉₊ : ℝ)
       feasible opt ∧ (∑ i ∈ I, opt i) = S ^ 2 / ε ^ 2 ∧
       S ^ 2 / ε ^ 2 ≤ (∑ i, |w i|) ^ 2 / ε ^ 2 ∧
       (∀ M, feasible M → S ^ 2 / ε ^ 2 ≤ ∑ i ∈ I, M i) ∧
       (∀ M, feasible M → ((∑ i ∈ I, M i) = S ^ 2 / ε ^ 2 ↔ ∀ i ∈ I, M i = opt i)) ∧
       feasible rounded ∧ (∑ i ∈ I, rounded i) ≤ S ^ 2 / ε ^ 2 + I.card)

end Quantum.FiniteState
