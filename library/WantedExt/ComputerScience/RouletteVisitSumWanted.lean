/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MonteCarloMatrixInversion
public import MathlibExt.Probability.RouletteExpectation

/-!
# The visit-sum estimator for matrix inversion

Unlike `RussianRoulette.stopStateEstimator_unbiased`, the target counts visits before the
walk stops as well. The unit denominator in `pathScore` makes each edge factor exactly `v`,
even on a path of probability zero.
-/

public section

open MeasureTheory

namespace RussianRoulette

/-- **Unbiasedness of the visit-sum estimator.** Let `i` and `j` be states in a finite set `S`
with decidable equality. Assume that the real matrix `A` on `S` is entrywise nonnegative and
every eigenvalue of its complexification has modulus less than one. Let `p` and `v` be real
kernels with `p k l ≥ 0`, `p k l * v k l = A k l` and every row sum of `p` strictly below one.

The walk starts at `i`. At each visit to `k` it moves to `l` with probability `p k l` or stops
with the remaining probability `q k > 0`, independently of the past given `k`. Use the law
of completed paths with the largest row sum as the bound, and any σ-algebra on lists in
which singletons are measurable. Starting with mass one, multiply the mass by `v k l` on
each move from `k` to `l`. The score `M` adds the current mass at every visit to `j`, including
the initial and final positions when applicable and counting repeated visits separately.
The empty list scores zero.

Then `1 - A` is invertible, `M` is integrable and its expectation is the `(i, j)` entry of the
inverse. Nonnegativity of `A` and positivity of all stop probabilities are assumptions here.

Source: [W. R. Wasow, *A note on the inversion of matrices by random walks* (pp. 78–79,
visit sum and comparison with the stop-state payment)][wasow1952note]; [G. E. Forsythe and
R. A. Leibler, *Matrix inversion by a Monte Carlo method* (Theorem 1, p. 128, stop-state
estimator)][forsythe1950matrix]. -/
theorem_wanted visitSumEstimator_unbiased {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace (List S)] [MeasurableSingletonClass (List S)]
    (A : Matrix S S ℝ) (hA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖z‖ < 1)
    (hA0 : ∀ k l, 0 ≤ A k l) (p v : S → S → ℝ) (hp : ∀ k l, 0 ≤ p k l)
    (hpv : ∀ k l, p k l * v k l = A k l) (hrow : ∀ k, ∑ l, p k l < 1) (i j : S) :
    let q : S → ℝ := fun k => 1 - ∑ l, p k l
    let μ : PMF (List S) :=
      pathPMF q p (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun k => ∑ l, p k l)
        ((Finset.sup'_lt_iff _).2 fun k _ => hrow k) hp (fun _ => sub_add_cancel 1 _)
        (fun k => Finset.le_sup' (fun k => ∑ l, p k l) (Finset.mem_univ k)) i
    let M := pathScore v (fun _ _ => 1) (fun k => if k = j then 1 else 0)
    IsUnit (1 - A) ∧ Integrable M μ.toMeasure ∧ ∫ l, M l ∂μ.toMeasure = (1 - A)⁻¹ i j

end RussianRoulette
