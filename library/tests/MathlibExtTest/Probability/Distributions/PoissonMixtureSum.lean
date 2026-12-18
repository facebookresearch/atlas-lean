/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonMixtureSum
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! Tests for sums of independent mixed Poisson counts.

Here `pᵢ = poissonMixtureReal νᵢ` and `p` is the formula of the sum, masses that are
probabilities when the `νᵢ` are probability measures.

* non-vacuity: independent gamma rates satisfy the hypotheses;
* at `0` the mass of the sum is the product of the masses at `0`;
* two factors at `1`: `p(1) = p₀(0) p₁(1) + p₀(1) p₁(0)`;
* with no factors the mass at `1` is `0`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace MathlibExtTest.Probability.Distributions.PoissonMixtureSum

/-- Non-vacuity: gamma laws with positive shapes and rates are finite measures on `[0, ∞)`, so
the theorem applies to independent gamma rates. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (k : ℕ) :
    poissonMixtureReal ((Measure.pi fun i => gammaMeasure (a i) (b i)).map fun x => ∑ i, x i) k =
      ∑ j ∈ univ.piAntidiag k, ∏ i, poissonMixtureReal (gammaMeasure (a i) (b i)) (j i) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (a i) (b i)) := fun i =>
    isProbabilityMeasure_gammaMeasure (ha i) (hb i)
  exact poissonMixtureReal_pi_map_sum (fun i => ae_nonneg_gammaMeasure _ _) k

/-- At `0` the mass of the sum is the product of the masses at `0`, `p(0) = ∏ᵢ pᵢ(0)`, as `j = 0`
is the only split of `0`; for probability measures, `P(∑ᵢ Nᵢ = 0) = ∏ᵢ P(Nᵢ = 0)`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)]
    (h0 : ∀ i, ∀ᵐ r ∂ν i, 0 ≤ r) :
    poissonMixtureReal ((Measure.pi ν).map fun x => ∑ i, x i) 0 =
      ∏ i, poissonMixtureReal (ν i) 0 := by
  rw [poissonMixtureReal_pi_map_sum h0, piAntidiag_zero, sum_singleton]
  rfl

/-- Two factors at `1`: `p(1) = p₀(0) p₁(1) + p₀(1) p₁(0)`. -/
example {ν : Fin 2 → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)] (h0 : ∀ i, ∀ᵐ r ∂ν i, 0 ≤ r) :
    poissonMixtureReal ((Measure.pi ν).map fun x => ∑ i, x i) 1 =
      poissonMixtureReal (ν 0) 0 * poissonMixtureReal (ν 1) 1 +
        poissonMixtureReal (ν 0) 1 * poissonMixtureReal (ν 1) 0 := by
  rw [poissonMixtureReal_pi_map_sum h0, piAntidiag_univ_fin_eq_antidiagonalTuple,
    Finset.Nat.antidiagonalTuple_two, sum_map]
  simp [Fin.prod_univ_two, Finset.Nat.antidiagonal_succ]

/-- With no factors the product measure is a point mass at the empty family, whose sum is `0`:
the mass at `1` is `0`. -/
example {ν : Fin 0 → Measure ℝ} :
    poissonMixtureReal ((Measure.pi ν).map fun x => ∑ i, x i) 1 = 0 := by
  have : ∀ i, IsFiniteMeasure (ν i) := fun i => i.elim0
  rw [poissonMixtureReal_pi_map_sum fun i => i.elim0]
  simp

end MathlibExtTest.Probability.Distributions.PoissonMixtureSum
