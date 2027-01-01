/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.ExponentialFamily
public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The Kullback–Leibler divergence in a finite exponential family

For the finite exponential family of `ExponentialFamily`, with log-partition function `A` and
laws `P η` (`densityFamily.law η`, the measure with density `p η` against counting measure), the
Kullback–Leibler divergence between two members is the Bregman divergence of `A`:

* `klDiv_law_eq_bregman`: `KL(P η ‖ P η')` is finite and equals
  `bregman A (fderiv ℝ A) η η' = A η' - A η - (fderiv ℝ A η) (η' - η)`
  (`MirrorDescent.bregman`); the symmetrized divergence `KL(P η ‖ P η') + KL(P η' ‖ P η)` equals
  `(η - η') ⬝ᵥ (mean η - mean η')`, where `mean η` is the gradient of `A` at `η`
  (`hasFDerivAt_logPartition`).
-/

@[expose] public section

namespace Cslib.MachineLearning.ExponentialFamily

open Finset Real MeasureTheory InformationTheory MathlibExt.Analysis.Convex.MirrorDescent
open scoped ENNReal

variable {X ι : Type*} [Fintype X] [Fintype ι] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
-- The density vanishes exactly where the base weight does.
private theorem ofReal_density_eq_zero_iff {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (T : X → ι → ℝ)
    (η : ι → ℝ) (x : X) : ENNReal.ofReal (density h T η x) = 0 ↔ h x = 0 := by
  rw [ENNReal.ofReal_eq_zero, density]
  constructor
  · intro hle
    exact le_antisymm (nonpos_of_mul_nonpos_left hle (exp_pos _)) (hh x)
  · intro h0
    rw [h0, zero_mul]

-- The mass of a point under the law of the family.
private theorem law_real_singleton {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (hpos : 0 < ∑ x, h x)
    (T : X → ι → ℝ) (η : ι → ℝ) (x : X) :
    ((densityFamily hh hpos T).law η).real {x} = density h T η x := by
  rw [measureReal_def, ProbabilityTheory.NormalizedDensityFamily.law,
    withDensity_apply _ (measurableSet_singleton x), lintegral_singleton' (measurable_of_finite _),
    Measure.count_singleton, mul_one]
  exact ENNReal.toReal_ofReal (mul_nonneg (hh x) (exp_pos _).le)

-- Two laws of the family are mutually absolutely continuous.
private theorem law_absolutelyContinuous {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (hpos : 0 < ∑ x, h x)
    (T : X → ι → ℝ) (η η' : ι → ℝ) :
    (densityFamily hh hpos T).law η ≪ (densityFamily hh hpos T).law η' := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  simp only [ProbabilityTheory.NormalizedDensityFamily.law] at hs ⊢
  rw [withDensity_apply_eq_zero' (measurable_of_finite _).aemeasurable] at hs ⊢
  refine measure_mono_null (fun x hx => ?_) hs
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨?_, hx2⟩
  have hx1' : ENNReal.ofReal (density h T η x) ≠ 0 := hx1
  change ENNReal.ofReal (density h T η' x) ≠ 0
  rw [ne_eq, ofReal_density_eq_zero_iff hh] at hx1' ⊢
  exact hx1'

-- The divergence as a real number.
private theorem toReal_klDiv_law {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (hpos : 0 < ∑ x, h x)
    (T : X → ι → ℝ) (η η' : ι → ℝ) :
    (klDiv ((densityFamily hh hpos T).law η) ((densityFamily hh hpos T).law η')).toReal =
      logPartition h T η' - logPartition h T η - (η' - η) ⬝ᵥ mean h T η := by
  have := (densityFamily hh hpos T).isProbabilityMeasure_law η
  have := (densityFamily hh hpos T).isProbabilityMeasure_law η'
  rw [toReal_klDiv_eq_sum (law_absolutelyContinuous hh hpos T η η') (by simp)]
  simp only [law_real_singleton hh hpos T]
  have hterm : ∀ x, density h T η x * log (density h T η x / density h T η' x) =
      density h T η x * ((η - η') ⬝ᵥ T x + (logPartition h T η' - logPartition h T η)) := by
    intro x
    by_cases h0 : h x = 0
    · simp [density, h0]
    · rw [density, density, mul_div_mul_left _ _ h0, ← exp_sub, log_exp, sub_dotProduct]
      ring
  simp only [hterm, mul_add, sum_add_distrib, ← sum_mul, sum_density hh hpos T, one_mul]
  have hmean : ∑ x, density h T η x * ((η - η') ⬝ᵥ T x) = (η - η') ⬝ᵥ mean h T η := by
    rw [mean, dotProduct_sum]
    exact sum_congr rfl fun x _ => by rw [dotProduct_smul, smul_eq_mul]
  rw [hmean, ← neg_sub η' η, neg_dotProduct]
  ring

/-- **The Kullback–Leibler divergence between members of a finite exponential family.** Let $X$
be a finite set, $\iota$ a finite index set, $h : X \to \mathbb{R}$ base weights with $h(x) \ge 0$
for every $x$ and $\sum_x h(x) > 0$, and $T : X \to \mathbb{R}^\iota$ a sufficient statistic.
Write $A(\eta) = \log \sum_x h(x) e^{\eta \cdot T(x)}$ for the log-partition function,
$\mu(\eta) = \sum_x p_\eta(x) T(x)$ for the mean of the statistic, and $P_\eta$ for the probability
measure on $X$ with mass $p_\eta(x) = h(x) e^{\eta \cdot T(x) - A(\eta)}$ at each point $x$. Then
for all $\eta, \eta' \in \mathbb{R}^\iota$, the Kullback–Leibler divergence
$\mathrm{KL}(P_\eta \,\Vert\, P_{\eta'})$ is finite and equals the Bregman divergence of $A$,
$$\mathrm{KL}(P_\eta \,\Vert\, P_{\eta'}) = A(\eta') - A(\eta) - DA(\eta)(\eta' - \eta),$$
where $DA(\eta)$ is the derivative of $A$ at $\eta$. Moreover
$$\mathrm{KL}(P_\eta \,\Vert\, P_{\eta'}) + \mathrm{KL}(P_{\eta'} \,\Vert\, P_\eta) =
(\eta - \eta') \cdot (\mu(\eta) - \mu(\eta')).$$

Source: derived here. Background: A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh,
*Clustering with Bregman Divergences*, Journal of Machine Learning Research 6 (2005) (not read;
unverified). -/
theorem klDiv_law_eq_bregman {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) (hpos : 0 < ∑ x, h x)
    (T : X → ι → ℝ) (η η' : ι → ℝ) :
    klDiv ((densityFamily hh hpos T).law η) ((densityFamily hh hpos T).law η') ≠ ∞ ∧
      (klDiv ((densityFamily hh hpos T).law η) ((densityFamily hh hpos T).law η')).toReal =
        bregman (logPartition h T) (fderiv ℝ (logPartition h T)) η η' ∧
      (klDiv ((densityFamily hh hpos T).law η) ((densityFamily hh hpos T).law η')).toReal +
          (klDiv ((densityFamily hh hpos T).law η') ((densityFamily hh hpos T).law η)).toReal =
        (η - η') ⬝ᵥ (mean h T η - mean h T η') := by
  have := (densityFamily hh hpos T).isProbabilityMeasure_law η
  refine ⟨klDiv_ne_top (law_absolutelyContinuous hh hpos T η η') Integrable.of_finite, ?_, ?_⟩
  · rw [toReal_klDiv_law hh hpos T, bregman, (hasFDerivAt_logPartition hh hpos T η).fderiv,
      dotL_apply]
  · rw [toReal_klDiv_law hh hpos T, toReal_klDiv_law hh hpos T, dotProduct_sub,
      ← neg_sub η η', neg_dotProduct]
    ring

end Cslib.MachineLearning.ExponentialFamily
