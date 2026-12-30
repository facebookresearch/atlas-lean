/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.PoissonTilt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Analysis.SpecialFunctions.Gamma.BinetLogGamma

/-!
# Laplace transforms for the family intensity

For a Poisson family measure with gamma jump intensity of shape `γ ≥ 0` and rate `r = 2 / s > 0`,
the Laplace transform of total mass at `t ≥ 0` is `((r + t) / r)^(-γ)`. Weighting by the sum of
squared family sizes multiplies this transform by `γ / (r + t)²`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped ENNReal

private theorem family_restrict (s γ : ℝ) :
    (gammaJumpIntensity (2 / s) γ).restrict (Ioi 0) = gammaJumpIntensity (2 / s) γ := by
  unfold gammaJumpIntensity
  rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict_of_subset Subset.rfl]

private noncomputable def density (s γ r : ℝ) : ℝ := γ / r * exp (-((2 / s) * r))

private theorem density_eq (s γ r : ℝ) : γ / r * exp (-((2 / s) * r)) = density s γ r := by
  unfold density
  ring_nf

private theorem integral_density (s γ : ℝ) (hγ : 0 ≤ γ) (f : ℝ → ℝ) :
    (∫ r, f r ∂gammaJumpIntensity (2 / s) γ) = ∫ r in Ioi 0, density s γ r * f r := by
  unfold gammaJumpIntensity
  simp_rw [density_eq]
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold density; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [density, smul_eq_mul,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hγ hr.le) (exp_pos _).le)]

private theorem density_int_iff {s γ : ℝ} (hγ : 0 ≤ γ) {f : ℝ → ℝ} :
    Integrable f (gammaJumpIntensity (2 / s) γ) ↔ IntegrableOn (fun r =>
      density s γ r * f r) (Ioi 0) := by
  unfold gammaJumpIntensity
  simp_rw [density_eq]
  rw [integrable_withDensity_iff_integrable_smul' (by unfold density; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  simp [density, ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hγ hr.le) (exp_pos _).le)]

private noncomputable abbrev massFn (r : ℝ) := max r 0

private theorem int_massFn {s γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) :
    Integrable massFn (gammaJumpIntensity (2 / s) γ) := by
  rw [density_int_iff hγ]
  have hrate : 0 < 2 / s := by positivity
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0).const_mul γ).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  simp only [massFn, max_eq_left hr.le, density, neg_mul]
  field_simp [hr.ne']

private theorem int_sq {s γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) :
    Integrable (fun r : ℝ => r ^ 2) (gammaJumpIntensity (2 / s) γ) := by
  rw [density_int_iff hγ]
  let a := 2 / s
  have ha : 0 < a := by dsimp [a]; positivity
  have hi : IntegrableOn (fun r : ℝ => r * exp (-(a * r))) (Ioi 0) := by
    by_contra hh
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
    have hg := Real.Gamma_nat_eq_factorial 1
    norm_num at hg
    norm_num [hg] at he
    rw [integral_undef hh] at he
    exact (ne_of_gt (by positivity)) he.symm
  apply (hi.const_mul γ).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  dsimp [density, a]
  field_simp [hr.ne']

private theorem exponent_value {s γ t : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ y, (1 - exp (-(t * massFn y))) ∂gammaJumpIntensity (2 / s) γ) = γ * log
      ((2 / s + t) / (2 / s)) := by
  let a := 2 / s
  have ha : 0 < a := by dsimp [a]; positivity
  rw [integral_density _ _ hγ]
  change _ = γ * log ((a + t) / a)
  rw [← MetaMathlibExt.BinetLogGamma.frullani_exp ha (add_pos_of_pos_of_nonneg ha ht),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [density, massFn, max_eq_left hr.le, add_mul, neg_add_rev, exp_add, a]
  ring

private theorem tilted_sq_value {s γ t : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (∫ y, exp (-(t * massFn y)) * y ^ 2 ∂gammaJumpIntensity (2 / s) γ) = γ / (2 / s + t) ^ 2 := by
  let a := 2 / s + t
  have ha : 0 < a := by dsimp [a]; positivity
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
  norm_num [hg, div_pow] at h
  rw [integral_density _ _ hγ]
  change _ = γ / a ^ 2
  rw [div_eq_mul_inv, ← h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [density, massFn, max_eq_left hr.le, a, add_mul, neg_add_rev, exp_add]
  field_simp [hr.ne']

private theorem massFn_ae {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} {W : Θ → Measure ℝ}
    {ν : Measure ℝ} (h : PoissonCountsOn Q W ν (Ioi 0)) :
    ∀ᵐ x ∂Q, (∫ y, massFn y ∂W x) = ∫ y, y ∂W x := by
  filter_upwards [h.2.2.1] with x hx
  apply integral_congr_ae
  have hh : ∀ᵐ r ∂W x, r ∈ Ioi (0 : ℝ) := mem_ae_iff.mpr hx
  exact hh.mono fun r hr => max_eq_left hr.le

variable {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q]
    {W : Θ → Measure ℝ} {s γ : ℝ} (h : PoissonCountsOn Q W (gammaJumpIntensity (2 / s) γ) (Ioi 0))

include h in
/-- The total family mass has the Laplace transform of a gamma variable with shape `γ` and
rate `2 / s`. This follows from the finite-count definition, not an extra law hypothesis. -/
public theorem family_mass_laplace (hs : 0 < s) (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, exp (-(t * ∫ y, y ∂W x)) ∂Q) = ((2 / s + t) / (2 / s)) ^ (-γ) := by
  have hf := (int_massFn hs hγ).const_mul t
  have L := familyPoisson_laplace h (f := fun y => t * massFn y) (by unfold massFn; fun_prop)
    (fun y => mul_nonneg ht (le_max_right ..)) (by rwa [family_restrict])
  simp_rw [integral_const_mul] at L
  rw [family_restrict, exponent_value hs hγ ht] at L
  have hpos : 0 < (2 / s + t) / (2 / s) := by positivity
  rw [rpow_def_of_pos hpos, show log ((2 / s + t) / (2 / s)) * -γ = -(γ * log
    ((2 / s + t) / (2 / s))) by ring, ← L]
  apply integral_congr_ae
  filter_upwards [massFn_ae h] with x hx
  rw [hx]

include h in
/-- The Laplace transform of the total family mass, weighted by the sum of squares of the
family sizes. -/
public theorem family_mass_tilted_sq (hs : 0 < s) (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, exp (-(t * ∫ y, y ∂W x)) * (∫ y : ℝ, y ^ 2 ∂W x) ∂Q) =
      ((2 / s + t) / (2 / s)) ^ (-γ) * (γ / (2 / s + t) ^ 2) := by
  have L := familyPoisson_tilted h (f := fun y => t * massFn y) (g := fun y => y ^ 2)
    (by unfold massFn; fun_prop) (by fun_prop) (fun y => mul_nonneg ht (le_max_right ..))
    (fun _ => sq_nonneg _) (by rw [family_restrict]; exact (int_massFn hs hγ).const_mul t)
    (by rw [family_restrict]; exact int_sq hs hγ)
  simp_rw [integral_const_mul] at L
  rw [family_restrict, exponent_value hs hγ ht, tilted_sq_value hs hγ ht] at L
  have hpos : 0 < (2 / s + t) / (2 / s) := by positivity
  rw [rpow_def_of_pos hpos, show log ((2 / s + t) / (2 / s)) * -γ = -(γ * log
    ((2 / s + t) / (2 / s))) by ring, ← L]
  apply integral_congr_ae
  filter_upwards [massFn_ae h] with x hx
  rw [hx]

omit [IsProbabilityMeasure Q] in
include h in
/-- Both family size sums are integrable on the sampling space, and the total size is
nonnegative almost surely. -/
public theorem family_mass_integrable (hs : 0 < s) (hγ : 0 ≤ γ) :
    (Integrable (fun x => ∫ y, y ∂W x) Q) ∧ (∀ᵐ x ∂Q, 0 ≤ ∫ y, y ∂W x) ∧
      Integrable (fun x => ∫ y : ℝ, y ^ 2 ∂W x) Q := by
  have hId := familyPoisson_test_integrable h (f := massFn) (by unfold massFn; fun_prop)
    (fun _ => le_max_right ..) (by rw [family_restrict]; exact int_massFn hs hγ)
  have hSq := familyPoisson_test_integrable h (f := fun y => y ^ 2) (by fun_prop)
    (fun _ => sq_nonneg _) (by rw [family_restrict]; exact int_sq hs hγ)
  exact ⟨hId.2.congr (massFn_ae h), (massFn_ae h).mono fun x hx => hx ▸ integral_nonneg
    (μ := W x) (fun r : ℝ => le_max_right r 0), hSq.2⟩

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
