/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Zeroth-order subcritical quasi-stationary law as an exponential mixture

In the setting of `quasiStationaryLaplace_firstOrder` (Burden and Griffiths 2023, Theorem 1),
with Malthusian growth parameter `α = -1/2`, the leading term of the expansion of the
quasi-stationary Laplace transform `ζ(φ)` as `θ → 0` (their Theorem 1, Eqs. (30)–(31)),

`ζ₀(φ) = ∑ i, π i / (1 + φ i)`,

is the Laplace transform of the mixture, with weights `π i`, of the exponential laws of mean `1`
on the coordinate axes (their Remark 1, Section 5).

## Main results

* `quasiStationaryLaplace_zerothOrder`: the Laplace transform of `zerothOrderMixture π` is
  `∑ i, π i / (1 + φ i)`.

## Implementation notes

The declarations keep the names they had as wanted statements. The proof splits the integral
over the weighted sum of measures, moves each term to the exponential law along `Pi.single i`,
where the test function is `y ↦ exp (-(φ i * y))`, and uses
`∫ exp (-(c * y)) d(Exp(1)) = 1 / (1 + c)` for `c > -1`.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3: Section 5, Remark 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace WantedExt.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrderWanted

open MathlibExt.Probability.MultitypeFellerDiffusion

/-- The mixture, with weights `π i`, of the exponential laws of mean `1` on the coordinate axes:
the `i`-th component is the pushforward of `expMeasure 1` along `y ↦ Pi.single i y`, weighted by
`π i`. -/
noncomputable def zerothOrderMixture {d : ℕ} (π : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  ∑ i, ENNReal.ofReal (π i) • (expMeasure 1).map (Pi.single i)

-- The exponential law of mean `1` has density `exp (-y)` on `(0, ∞)`, so the test function
-- `exp (-(c * y))` integrates there as `exp (-(1 + c) * y)`.
private theorem expMeasure_one_integrand (c y : ℝ) :
    1 * Real.exp (-(1 * y)) * Real.exp (-(c * y)) = Real.exp (-(1 + c) * y) := by
  rw [one_mul, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_exp_neg_mul_expMeasure_one {c : ℝ} (hc : -1 < c) :
    Integrable (fun y => Real.exp (-(c * y))) (expMeasure 1) := by
  rw [integrable_expMeasure_iff one_pos]
  simp_rw [expMeasure_one_integrand]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

-- The Laplace transform of the exponential law of mean `1` at `c > -1`.
private theorem integral_exp_neg_mul_expMeasure_one {c : ℝ} (hc : -1 < c) :
    ∫ y, Real.exp (-(c * y)) ∂(expMeasure 1) = 1 / (1 + c) := by
  rw [integral_expMeasure_eq_setIntegral one_pos]
  simp_rw [expMeasure_one_integrand]
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

-- The statement keeps the hypothesis `∑ i, π i = 1` of the wanted statement; the proof does not
-- use it.
set_option linter.unusedVariables false in
/-- **Zeroth-order subcritical quasi-stationary law as an exponential mixture** (Burden and
Griffiths 2023, Remark 1 of Section 5, numbered as in arXiv:2107.13197v3). In the setting of
`quasiStationaryLaplace_firstOrder` with $\alpha = -1/2$, let $\pi$ be probability weights
($\pi_i \ge 0$, $\sum_i \pi_i = 1$; in the source, the stationary distribution of the irreducible
stochastic matrix $P$) and $\varphi$ with $\varphi_i > 0$ for all $i$. Then the Laplace transform at
$\varphi$ of the mixture `zerothOrderMixture π` is $\sum_i \pi_i / (1 + \varphi_i)$.

Source: C. J. Burden and R. C. Griffiths, "The stationary and quasi-stationary properties of
neutral multi-type branching process diffusions", Stochastic Models 39 (2023), 185–218,
https://doi.org/10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3,
https://arxiv.org/abs/2107.13197v3: Remark 1 (Section 5). -/
theorem quasiStationaryLaplace_zerothOrder {d : ℕ} (π : Fin d → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) :
    ∫ x, laplaceTest φ x ∂(zerothOrderMixture π) = ∑ i, π i / (1 + φ i) := by
  have hcont : Continuous (laplaceTest φ) := by
    unfold laplaceTest dotProduct
    fun_prop
  have hsingle : ∀ i : Fin d, AEMeasurable (@Pi.single (Fin d) (fun _ => ℝ) _ _ i) (expMeasure 1) :=
    fun i => by exact (continuous_single i).aemeasurable
  have hcomp : ∀ i, (fun y : ℝ => laplaceTest φ (Pi.single i y)) =
      fun y => Real.exp (-(φ i * y)) := fun i => by
    funext y
    simp [laplaceTest, dotProduct_single]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (laplaceTest φ) (ENNReal.ofReal (π i) • (expMeasure 1).map (Pi.single i)) := by
    intro i _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hcont.aestronglyMeasurable (hsingle i), Function.comp_def,
      hcomp i]
    exact integrable_exp_neg_mul_expMeasure_one (by linarith [hφ i])
  rw [zerothOrderMixture, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_map (hsingle i) hcont.aestronglyMeasurable, hcomp i,
    integral_exp_neg_mul_expMeasure_one (by linarith [hφ i]), ENNReal.toReal_ofReal (hπ_nonneg i),
    smul_eq_mul, mul_one_div]

end WantedExt.Biology.PopulationGenetics.Diffusion.QuasiStationaryZerothOrderWanted
