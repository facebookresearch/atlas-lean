/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial competitors on a ball

Smoothly truncate the radial density `s ^ (1 - n)` at the two ends of the exterior
interval. Integrating the density towards infinity gives a function constant on the
ball. Its energy before normalization is bounded by the mass of the density times
the area of the unit sphere.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace MathlibExt.Analysis.AsymmetricCapacity

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def density (n : ℕ) (r M s : ℝ) : ℝ :=
  Real.smoothTransition (M * (s - r)) * Real.smoothTransition (M - s) *
    s ^ (1 - (n : ℝ))

variable {n : ℕ} {r M : ℝ}

private lemma density_left (hM : 0 < M) {s : ℝ} (hs : s ≤ r) : density n r M s = 0 := by
  simp [density, Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hM.le (sub_nonpos.mpr hs))]

private lemma density_right {s : ℝ} (hs : M ≤ s) : density n r M s = 0 := by
  simp [density, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)]

private lemma density_smooth (hr : 0 < r) (hM : 0 < M) : ContDiff ℝ ∞ (density n r M) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with s hs using density_left hM hs.le
  · have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h₁ : ContDiff ℝ ∞ (fun s ↦ Real.smoothTransition (M * (s - r))) :=
      ht.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have h₂ : ContDiff ℝ ∞ (fun s ↦ Real.smoothTransition (M - s)) :=
      ht.comp (contDiff_const.sub contDiff_id)
    exact (h₁.mul h₂).contDiffAt.mul (contDiffAt_id.rpow contDiffAt_const hx)

private lemma density_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ density n r M s ∧ density n r M s ≤ s ^ (1 - (n : ℝ)) := by
  have ht (x : ℝ) := Real.smoothTransition.nonneg x
  unfold density
  constructor
  · exact mul_nonneg (mul_nonneg (ht _) (ht _)) (Real.rpow_nonneg hs _)
  · exact mul_le_of_le_one_left (Real.rpow_nonneg hs _)
      ((mul_le_of_le_one_left (ht _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _))

private lemma primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (M : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ ∫ t in s..M, f t) ∧
    ∀ s, HasDerivAt (fun s ↦ ∫ t in s..M, f t) (-f s) s := by
  have hd (s : ℝ) : HasDerivAt (fun x ↦ ∫ t in x..M, f t) (-f s) s :=
    intervalIntegral.integral_hasDerivAt_left (hf.continuous.intervalIntegrable _ _)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, ?_⟩, hd⟩
  rw [show deriv (fun x ↦ ∫ t in x..M, f t) = -f from funext fun x ↦ (hd x).deriv]
  exact hf.neg

private lemma primitive_left {f : ℝ → ℝ} (hl : ∀ s ≤ r, f s = 0)
    (hr : r ≤ M) {s : ℝ} (hs : s ≤ r) : (∫ t in s..M, f t) = ∫ t in r..M, f t := by
  rw [intervalIntegral.integral_of_le (hs.trans hr), intervalIntegral.integral_of_le hr]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
    (Ioc_subset_Ioc_left hs) (Eventually.of_forall fun t ht ↦ hl t ?_)
  exact le_of_not_gt fun h ↦ ht.2 ⟨h, ht.1.2⟩

private lemma primitive_right {f : ℝ → ℝ} (hh : ∀ s, M ≤ s → f s = 0)
    {s : ℝ} (hs : M ≤ s) : (∫ t in s..M, f t) = 0 := by
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs]
  have h : (∫ t in Ioc M s, f t) = ∫ _t in Ioc M s, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hh t ht.1.le
  rw [h, integral_zero, neg_zero]

private lemma radial_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hr : 0 < r) (hM : r ≤ M)
    (hl : ∀ s ≤ r, f s = 0) (hh : ∀ s, M ≤ s → f s = 0) (hp : ∀ s, 0 ≤ s → 0 ≤ f s) :
    ∃ u : V n → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ x ∈ ball (0 : V n) r, u x = ∫ t in Ioi r, f t) ∧
      ∀ x, ‖fderiv ℝ u x‖ ≤ f ‖x‖ := by
  let F := fun s ↦ ∫ t in s..M, f t
  let u := fun x : V n ↦ F ‖x‖
  obtain ⟨hc, hd⟩ := primitive_smooth hf M
  have hzero : u =ᶠ[𝓝 (0 : V n)] fun _ ↦ F r := by
    filter_upwards [ball_mem_nhds (0 : V n) hr] with x hx
    exact primitive_left hl hM (by simpa using (ball_subset_closedBall hx))
  refine ⟨u, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · exact hc.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M) ?_
    intro x hx
    by_contra h
    have hlt : M < ‖x‖ := by simpa using h
    exact hx (primitive_right hh hlt.le)
  · intro x hx
    have hx' : ‖x‖ < r := by simpa using hx
    change (∫ t in ‖x‖..M, f t) = _
    rw [primitive_left hl hM hx'.le, intervalIntegral.integral_of_le hM]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioc_subset_Ioi_self (Eventually.of_forall fun t ht ↦ hh t
        (le_of_not_gt fun h ↦ ht.2 ⟨ht.1, h.le⟩))).symm
  · intro x
    by_cases hx : x = 0
    · subst x
      rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hp _ (norm_nonneg _)
    have hnorm : DifferentiableAt ℝ (norm : V n → ℝ) x :=
      (contDiffAt_norm ℝ (n := ∞) hx).differentiableAt (by simp)
    change ‖fderiv ℝ (F ∘ norm) x‖ ≤ _
    rw [fderiv_comp x (hd ‖x‖).differentiableAt hnorm]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [← norm_deriv_eq_norm_fderiv, (hd ‖x‖).deriv, norm_neg,
      Real.norm_of_nonneg (hp _ (norm_nonneg _))]
    apply mul_le_of_le_one_right (hp _ (norm_nonneg _))
    simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lipschitzWith_one_norm)

private lemma density_energy (hn : 0 < n) (hr : 0 < r) (hM : 0 < M) :
    (∫ x : V n, density n r M ‖x‖ ^ 2) ≤
      n * volume.real (ball (0 : V n) 1) * ∫ s in Ioi r, density n r M s := by
  let : NeZero n := ⟨hn.ne'⟩
  let f := density n r M
  have hi : Integrable f volume := by
    refine (density_smooth hr hM).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := r) (b := M)) ?_)
    intro s hs
    exact ⟨le_of_not_gt fun h ↦ hs (density_left hM h.le),
      le_of_not_gt fun h ↦ hs (density_right h.le)⟩
  rw [integral_fun_norm_addHaar (volume : Measure (V n)) (fun s ↦ f s ^ 2),
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have heq : (∫ s in Ioi 0, f s) = ∫ s in Ioi r, f s := by
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Ioi_subset_Ioi hr.le) (Eventually.of_forall fun s hs ↦ density_left hM (le_of_not_gt hs.2))
  refine le_trans ?_ heq.le
  refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 ≤ s ^ (n - 1) * f s ^ 2
    have hs' : 0 < s := hs
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hpow : s ^ (n - 1) * s ^ (1 - (n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs', Nat.cast_sub hn, Nat.cast_one,
        show (n : ℝ) - 1 + (1 - n) = 0 by ring, Real.rpow_zero]
    change s ^ (n - 1) * f s ^ 2 ≤ f s
    rw [sq, ← mul_assoc]
    exact mul_le_of_le_one_left (density_bounds hs'.le).1
      ((mul_le_mul_of_nonneg_left (density_bounds hs'.le).2 (pow_nonneg hs'.le _)).trans_eq hpow)

private lemma mass_limit (hn : 3 ≤ n) (hr : 0 < r) :
    Tendsto (fun M ↦ ∫ s in Ioi r, density n r M s) atTop
      (𝓝 (r ^ 2 / (r ^ n * ((n : ℝ) - 2)))) := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 1 - (n : ℝ) < -1 := by linarith
  have hlim : Tendsto (fun M ↦ ∫ s in Ioi r, density n r M s) atTop
      (𝓝 (∫ s in Ioi r, s ^ (1 - (n : ℝ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ s ^ (1 - (n : ℝ)))
      ?_ ?_ (integrableOn_Ioi_rpow_of_lt hn₀ hr) ?_
    · filter_upwards [eventually_gt_atTop 0] with M hM
      exact (density_smooth hr hM).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun M ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hb := density_bounds (n := n) (r := r) (M := M) (hr.trans hs).le
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 / (s - r)), eventually_ge_atTop (s + 1)] with M h₁ h₂
      rw [density, Real.smoothTransition.one_of_one_le ((div_le_iff₀ (sub_pos.mpr hs)).mp h₁),
        Real.smoothTransition.one_of_one_le (show 1 ≤ M - s by linarith), one_mul, one_mul]
  rw [integral_Ioi_rpow_of_lt hn₀ hr, show 1 - (n : ℝ) + 1 = 2 - n by ring,
    Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_two] at hlim
  convert hlim using 2
  rw [show 2 - (n : ℝ) = -(n - 2 : ℝ) by ring, neg_div_neg_eq, div_mul_eq_div_div]

private lemma radial_test (hn : 0 < n) (hr : 0 < r) (hM : r ≤ M)
    (hm : 0 < ∫ s in Ioi r, density n r M s) :
    ∃ v : V n → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x ∈ ball (0 : V n) r, 1 ≤ v x) ∧
      (∫ x, ‖fderiv ℝ v x‖ ^ 2) ≤
        n * volume.real (ball (0 : V n) 1) / (∫ s in Ioi r, density n r M s) := by
  let f := density n r M
  let A := ∫ s in Ioi r, f s
  have hM' := hr.trans_le hM
  have hf : ContDiff ℝ ∞ f := density_smooth hr hM'
  obtain ⟨u, hu, hs, hball, hgrad⟩ := radial_primitive (n := n) hf hr hM
    (fun _ h ↦ density_left hM' h) (fun _ h ↦ density_right h) (fun _ h ↦ (density_bounds h).1)
  have hcomp : HasCompactSupport (fun x : V n ↦ f ‖x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M) ?_
    intro x hx
    by_contra h
    have hlt : M < ‖x‖ := by simpa using h
    exact hx (by simp [f, density_right hlt.le])
  have hi : Integrable (fun x : V n ↦ f ‖x‖ ^ 2) volume :=
    ((hf.continuous.comp continuous_norm).pow 2).integrable_of_hasCompactSupport hcomp
  have hE : (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤ n * volume.real (ball (0 : V n) 1) * A := by
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun x ↦ sq_nonneg _) hi ?_)
      (density_energy hn hr hM')
    exact Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hgrad x) _
  refine ⟨fun x ↦ A⁻¹ * u x, contDiff_const.mul hu, ?_, ?_, ?_⟩
  · exact hs.mul_left (f := fun _ ↦ A⁻¹)
  · intro x hx
    change 1 ≤ A⁻¹ * u x
    rw [hball x hx]
    exact (inv_mul_cancel₀ hm.ne').ge
  · have hd (x : V n) : ‖fderiv ℝ (fun y ↦ A⁻¹ * u y) x‖ ^ 2 = A⁻¹ ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
      rw [fderiv_const_mul (hu.differentiable (by simp) x), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hm.le), mul_pow]
    simp_rw [hd]
    rw [integral_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
    change _ ≤ _ / A
    have hA : 0 < A := hm
    field_simp
    exact le_rfl

/-- In dimension `n ≥ 3`, let `V` be the volume of the open ball of radius `r > 0`
about the origin. A common lower bound on the Dirichlet energies of all smooth
compactly supported real functions at least one on this ball is at most
`n (n - 2) V / r²`. -/
public theorem ball_energy_bound (hn : 3 ≤ n) (hr : 0 < r) {B : ℝ}
    (hB : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, 1 ≤ v x) → B ≤ ∫ x, ‖fderiv ℝ v x‖ ^ 2) :
    B ≤ n * ((n : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) / r ^ 2 := by
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  have hd : 0 < (n : ℝ) - 2 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have hA : 0 < r ^ 2 / (r ^ n * ((n : ℝ) - 2)) := by positivity
  have hlim := mass_limit hn hr
  have h := (tendsto_const_nhds (x := n * volume.real (ball (0 : V n) 1))).div hlim hA.ne'
  have hle : B ≤ n * volume.real (ball (0 : V n) 1) / (r ^ 2 / (r ^ n * ((n : ℝ) - 2))) := by
    refine ge_of_tendsto h ?_
    filter_upwards [hlim.eventually_const_lt hA, eventually_ge_atTop r] with M hm hM
    obtain ⟨v, hv, hs, hb, he⟩ := radial_test hn' hr hM hm
    exact (hB v hv hs hb).trans he
  rw [measureReal_def, Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
  exact hle.trans_eq (by field_simp)

end MathlibExt.Analysis.AsymmetricCapacity
