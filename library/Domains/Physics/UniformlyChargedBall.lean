/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathlibExt.Analysis.InnerProductSpace.NewtonianKernel
import MathlibExt.Analysis.PDE.LaplaceMeanValue

/-! # Electric field of a uniformly charged ball -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set Real Filter
open scoped Topology RealInnerProductSpace

namespace WantedExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : V) 1
local notation "σ" => Measure.toSphere (volume : Measure V)

-- Both Coulomb kernels are locally integrable, even on a ball containing the pole.
private lemma kernels_integrable (R : ℝ) (x : V) :
    IntegrableOn (fun y : V ↦ (‖x - y‖ ^ 3)⁻¹ • (x - y)) (closedBall 0 R) ∧
    IntegrableOn (fun y : V ↦ ‖x - y‖⁻¹) (closedBall 0 R) := by
  have shift {F : Type} [NormedAddCommGroup F] {f : V → F} (h : LocallyIntegrable f) :
      IntegrableOn (fun y ↦ f (x - y)) (closedBall 0 R) := by
    apply LocallyIntegrable.integrableOn_isCompact _ (isCompact_closedBall ..)
    apply (locallyIntegrable_map_homeomorph (Homeomorph.subLeft x)).1
    change LocallyIntegrable f (Measure.map (fun y ↦ x - y) volume)
    rwa [map_sub_left_eq_self]
  constructor
  · apply shift (f := fun z ↦ (‖z‖ ^ 3)⁻¹ • z)
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
    · filter_upwards with z
      rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg z),
        Real.rpow_two, one_mul]
      by_cases hz : z = 0
      · simp [hz]
      · exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hz])
    · fun_prop
  · apply shift (f := fun z ↦ ‖z‖⁻¹)
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by norm_num)
    · filter_upwards with z
      simp [Real.rpow_neg_one]
    · fun_prop

-- In polar coordinates the volume element is the sphere measure times s² ds.
private lemma integrate_shells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (hf : Integrable f) :
    ∫ y, f y = ∫ s in Ioi (0 : ℝ), s ^ 2 • ∫ u : S, f (s • (u : V)) ∂σ := by
  let e := homeomorphUnitSphereProd V
  let g := fun p : S × Ioi (0 : ℝ) ↦ f (p.2.val • (p.1 : V))
  have hcomp : (g ∘ e) = fun y : ({0}ᶜ : Set V) ↦ f y.val := by
    funext y
    change f _ = f _
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  have hm := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have hi : Integrable g ((σ).prod (volumeIoiPow (Module.finrank ℝ V - 1))) := by
    apply (hm.integrable_comp_emb e.measurableEmbedding).1
    rw [show (g ∘ homeomorphUnitSphereProd V) = _ from hcomp]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hf.integrableOn
  calc
    _ = ∫ y : ({0}ᶜ : Set V), f ↑y ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ p, g p ∂(σ).prod (volumeIoiPow (Module.finrank ℝ V - 1)) := by
      rw [← hcomp]
      exact hm.integral_comp e.measurableEmbedding g
    _ = _ := by
      rw [integral_prod_symm _ hi]
      simp only [g, finrank_euclideanSpace_fin, Nat.reduceSub, volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul
        ((measurable_subtype_coe.pow_const 2).real_toNNReal)]
      simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _)]
      exact integral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (fun t : ℝ ↦ t ^ 2 • ∫ u : S, f (t • (u : V)) ∂σ)

-- Cutting off the integrand at the radius of the ball cuts off the radial integral.
private lemma ball_shells {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 ≤ R) (f : V → F) (hf : IntegrableOn f (closedBall 0 R)) :
    ∫ y in closedBall (0 : V) R, f y = ∫ s in (0 : ℝ)..R, s ^ 2 • ∫ u : S, f (s • (u : V)) ∂σ := by
  rw [← integral_indicator measurableSet_closedBall, integrate_shells _
    ((integrable_indicator_iff measurableSet_closedBall).2 hf), intervalIntegral.integral_of_le hR]
  let a := fun s : ℝ ↦ s ^ 2 • ∫ u : S, f (s • (u : V)) ∂σ
  change _ = ∫ s in Ioc 0 R, a s
  rw [show Ioc (0 : ℝ) R = Ioi 0 ∩ Iic R from rfl, ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hpos : 0 < s := hs
  by_cases h : s ≤ R <;>
    simp [a, indicator, norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg hpos.le, h]

-- The unnormalized potential of a spherical shell.
private def shell (s : ℝ) (x : V) : ℝ := ∫ u : S, ‖x - s • (u : V)‖⁻¹ ∂σ

-- Away from the moving pole the spherical average is continuous in the radius.
private lemma shell_cont (x : V) : ContinuousOn (fun t ↦ shell t x) (Ioo (-‖x‖) ‖x‖) := by
  let : LocallyCompactSpace (Ioo (-‖x‖) ‖x‖) := isOpen_Ioo.locallyCompactSpace
  apply continuousOn_iff_continuous_domRestrict.2
  let f := fun (t : Ioo (-‖x‖) ‖x‖) (u : S) ↦ ‖x - t.val • (u : V)‖⁻¹
  have h : Continuous f.uncurry := by
    apply Continuous.inv₀ (by fun_prop)
    rintro ⟨t, u⟩
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have := congrArg norm he
    rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] at this
    exact (abs_lt.mpr t.2).ne this.symm
  change Continuous (fun t ↦ ∫ u : S, f t u ∂σ)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := σ) h (isCompact_univ (X := S)))

-- Reflection in x/2 sends the source ball to the ball centered at x. On a ball
-- avoiding the origin, the Newtonian kernel equals its own ball average.
private lemma exterior_of_average (x : V) {t : ℝ} (ht : 0 < t)
    (hav : (⨍ y in closedBall x t, ‖y‖⁻¹) = ‖x‖⁻¹) :
    ∫ y in closedBall (0 : V) t, ‖x - y‖⁻¹ = t ^ 3 * (4 * π / (3 * ‖x‖)) := by
  have hpre : (fun y ↦ x - y) ⁻¹' closedBall x t = closedBall (0 : V) t := by
    ext y
    simp [mem_closedBall, dist_eq_norm]
  rw [← hpre, (measurePreserving_sub_left volume x).setIntegral_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding (fun y : V ↦ ‖y‖⁻¹) (closedBall x t),
    ← measure_smul_setAverage _ measure_closedBall_lt_top.ne, hav, smul_eq_mul,
    measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal (by positivity)]
  ring

-- The exterior ball average follows from harmonicity of the Newtonian kernel.
open MathlibExt.Analysis.Calculus.NormPowTwoSubDimHarmonicWanted in
private lemma exterior_ball (x : V) (t : ℝ) (ht : 0 < t) (htx : t < ‖x‖) :
    ∫ y in closedBall (0 : V) t, ‖x - y‖⁻¹ = t ^ 3 * (4 * π / (3 * ‖x‖)) := by
  have hk : InnerProductSpace.HarmonicOnNhd (fun z : V ↦ ‖z‖⁻¹) ({0}ᶜ : Set V) := by
    simpa only [Nat.reduceSub, pow_one, one_div] using
      harmonicOnNhd_one_div_norm_pow_sub_two (m := 3) (by decide)
  apply exterior_of_average x ht
  apply (MathlibExt.Analysis.PDE.LaplaceMeanValueWanted.harmonicOnNhd_iff_forall_average_closedBall
    isOpen_compl_singleton hk.contDiffOn).mp hk x t ht
  intro z hz hzero
  have he : z = 0 := hzero
  subst z
  exact htx.not_ge (by simpa [mem_closedBall] using hz)

-- Differentiate the exterior ball average in the radius to recover the shell potential.
private lemma shell_outside (x : V) {s : ℝ} (hs : 0 < s) (hsx : s < ‖x‖) :
    shell s x = 4 * π / ‖x‖ := by
  let f := fun t : ℝ ↦ t ^ 2 * shell t x
  have hc : ContinuousOn f (Ioo (-‖x‖) ‖x‖) :=
    (continuous_id.pow 2).continuousOn.mul (shell_cont x)
  have hmem : s ∈ Ioo (-‖x‖) ‖x‖ := ⟨by linarith [norm_nonneg x], hsx⟩
  have hi : IntervalIntegrable f volume 0 s := by
    apply ContinuousOn.intervalIntegrable (hc.mono _)
    rw [uIcc_of_le hs.le]
    intro t ht
    exact ⟨by linarith [ht.1, norm_nonneg x], ht.2.trans_lt hsx⟩
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo s hmem) (hc.continuousAt (isOpen_Ioo.mem_nhds hmem))
  have he : (fun t ↦ ∫ u in (0 : ℝ)..t, f u) =ᶠ[𝓝 s]
      fun t ↦ t ^ 3 * (4 * π / (3 * ‖x‖)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo 0 ‖x‖ from ⟨hs, hsx⟩)] with t ht
    rw [← exterior_ball x t ht.1 ht.2, ball_shells ht.1.le _ (kernels_integrable t x).2]
    rfl
  have hder := hd.unique
    ((((hasDerivAt_id s).pow 3).mul_const (4 * π / (3 * ‖x‖))).congr_of_eventuallyEq he)
  change s ^ 2 * shell s x = _ at hder
  apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
  simp only [id_eq] at hder
  convert hder using 1
  ring

-- For fixed angle the distance is symmetric in the two radii.
private lemma swap_radii (r t : ℝ) (v u : S) : ‖r • (v : V) - t • (u : V)‖ =
    ‖t • (v : V) - r • (u : V)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, sq_abs]
  ring

-- Newton's shell formula away from the shell itself; no value there is needed for Fubini.
private lemma shell_formula {s : ℝ} (hs : 0 < s) (x : V) (hne : s ≠ ‖x‖) :
    shell s x = 4 * π / max s ‖x‖ := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]
    exact shell_outside x hs h
  rw [max_eq_left h.le]
  by_cases hx : x = 0
  · subst x
    simp only [shell, zero_sub, norm_neg, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hs.le, integral_const, smul_eq_mul]
    rw [toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * 4 / 3)]
    ring
  · let v : S := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
    have hv : ‖x‖ • (v : V) = x := by simp [v, smul_smul, hx]
    have hsn : ‖s • (v : V)‖ = s := by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hs]
    have he : shell s x = shell ‖x‖ (s • (v : V)) := by
      unfold shell
      apply integral_congr_ae
      filter_upwards with u
      rw [← hv, swap_radii ‖x‖ s v u, hv]
    have hlt : ‖x‖ < ‖s • (v : V)‖ := by simpa only [hsn] using h
    rw [he, shell_outside _ (norm_pos_iff.mpr hx) hlt, hsn]

-- The vector kernel without the physical normalization.
private def force (z : V) : V := (‖z‖ ^ 3)⁻¹ • z

-- The differential of the translated scalar kernel is minus its Coulomb field.
private lemma kernel_deriv (x y : V) (h : x ≠ y) :
    HasFDerivAt (fun z : V ↦ ‖z - y‖⁻¹) (innerSL ℝ (-force (x - y))) x := by
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq).sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hd
  have he := (hasDerivAt_inv hn).comp_hasFDerivAt x hd
  have hmap : (innerSL ℝ) (-force (x - y)) =
      -(‖x - y‖ ^ 2)⁻¹ • (1 / (2 * ‖x - y‖)) •
        (2 • innerSL ℝ (x - y)) ∘L (ContinuousLinearMap.id ℝ V) := by
    ext v
    simp [force, innerSL_apply_apply]
    field_simp
  rw [hmap]
  exact he

-- Off a shell the pole stays uniformly away from the compact angular domain, so the
-- shell potential can be differentiated under the integral sign.
private lemma shell_deriv {s : ℝ} (hs : 0 < s) (x : V) (hne : ‖x‖ ≠ s) :
    HasFDerivAt (shell s) (innerSL ℝ (-(∫ u : S, force (x - s • (u : V)) ∂σ))) x := by
  let U := {z : V | ‖z‖ ≠ s}
  have hU : IsOpen U := isOpen_ne_fun continuous_norm continuous_const
  have hn (z : V) (hz : z ∈ U) (u : S) : z ≠ s • (u : V) := by
    rintro rfl
    exact hz (by simp [norm_smul, norm_eq_of_mem_sphere, abs_of_pos hs])
  let f := fun (z : V) (u : S) ↦ ‖z - s • (u : V)‖⁻¹
  have hd (z : V) (hz : z ∈ U) (u : S) := kernel_deriv z (s • (u : V)) (hn z hz u)
  have hg (p : V × S) (hp : p ∈ U ×ˢ univ) : ‖p.1 - s • (p.2 : V)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn p.1 hp.1 p.2))
  have hdist : Continuous (fun p : V × S ↦ p.1 - s • (p.2 : V)) := by fun_prop
  have hc : ContinuousOn f.uncurry (U ×ˢ univ) := hdist.norm.continuousOn.inv₀ hg
  have hd' : ContinuousOn (fun p : V × S ↦ fderiv ℝ (fun z ↦ f z p.2) p.1) (U ×ˢ univ) := by
    apply ContinuousOn.congr (f := fun p : V × S ↦ innerSL ℝ (-force (p.1 - s • (p.2 : V))))
    · apply (innerSL ℝ).continuous.comp_continuousOn
      apply ContinuousOn.neg
      exact (((hdist.norm.pow 3).continuousOn.inv₀ (fun p hp ↦ pow_ne_zero 3 (hg p hp))).smul
        hdist.continuousOn)
    · intro p hp
      exact (hd p.1 hp.1 p.2).fderiv
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv (μ := σ) (F := f)
    (hU.mem_nhds hne) isCompact_univ MeasurableSet.univ (measure_ne_top _ _) (Subset.rfl)
    hc (fun u _ z hz ↦ (hd z hz u).differentiableAt.differentiableWithinAt) hd'
  have hrep (u : S) : fderiv ℝ (fun z ↦ f z u) x = innerSL ℝ (-force (x - s • (u : V))) :=
    (hd x hne u).fderiv
  simp only [setIntegral_univ, hrep] at hi
  let L := (InnerProductSpace.toDual ℝ V).toLinearIsometry
  change HasFDerivAt (shell s) (∫ u : S, L (-force (x - s • (u : V))) ∂σ) x at hi
  rw [L.integral_comp_comm, integral_neg] at hi
  exact hi

-- Differentiating Newton's shell formula gives a point field outside and zero inside.
private lemma shell_force {s : ℝ} (hs : 0 < s) (x : V) (hne : s ≠ ‖x‖) :
    ∫ u : S, force (x - s • (u : V)) ∂σ = if s < ‖x‖ then (4 * π) • force x else 0 := by
  have hd := shell_deriv hs x hne.symm
  apply neg_injective
  apply (innerSL_inj (𝕜 := ℝ)).mp
  apply hd.unique
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h]
    have hx : x ≠ 0 := norm_pos_iff.mp (hs.trans h)
    have hk := (kernel_deriv x 0 hx).const_mul (4 * π)
    simp only [sub_zero] at hk
    have hmap : innerSL ℝ (-((4 * π) • force x)) = (4 * π) • innerSL ℝ (-force x) := by simp
    rw [hmap]
    apply hk.congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds h] with z hz
    rw [shell_formula hs z hz.ne, max_eq_right hz.le, div_eq_mul_inv]
  · rw [ite_eq_right h.not_gt, neg_zero, map_zero]
    apply (hasFDerivAt_const (4 * π / s) x).congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds h] with z hz
    rw [shell_formula hs z hz.ne', max_eq_left hz.le]

-- Split the radial integral at the observation radius. The shell on which the two
-- branches meet is a single radius and contributes no mass.
private lemma radial_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (g a b : ℝ → F) (ha : Continuous a) (hb : Continuous b)
    (hlo : ∀ t, 0 < t → t < r → g t = a t) (hhi : ∀ t, r < t → g t = b t) :
    ∫ t in (0 : ℝ)..R, g t = (∫ t in (0 : ℝ)..min r R, a t) + ∫ t in min r R..R, b t := by
  have hm := le_min hr hR
  have hmR := min_le_right r R
  have hl : g =ᵐ[volume.restrict (uIoc 0 (min r R))] a := by
    rw [uIoc_of_le hm]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne r)]
      with t ht hne using hlo t ht.1 (lt_of_le_of_ne (ht.2.trans (min_le_left ..)) hne)
  have hh : g =ᵐ[volume.restrict (uIoc (min r R) R)] b := by
    rw [uIoc_of_le hmR]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hhi t (lt_of_not_ge fun h ↦ ht.1.not_ge (le_min h ht.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((ha.intervalIntegrable ..).congr_ae hl.symm) ((hb.intervalIntegrable ..).congr_ae hh.symm),
    intervalIntegral.integral_congr_ae_restrict hl, intervalIntegral.integral_congr_ae_restrict hh]

-- Integrate the two shell laws up to the source radius.
private lemma ball_values {R : ℝ} (hR : 0 < R) (x : V) :
    let m := min ‖x‖ R
    (∫ y in closedBall (0 : V) R, force (x - y)) = (m ^ 3 / 3) • (4 * π) • force x ∧
    (∫ y in closedBall (0 : V) R, ‖x - y‖⁻¹) =
      (4 * π / ‖x‖) * (m ^ 3 / 3) + 4 * π * ((R ^ 2 - m ^ 2) / 2) := by
  dsimp only
  obtain ⟨hv, hp⟩ := kernels_integrable R x
  constructor
  · rw [ball_shells hR.le (fun y ↦ force (x - y)) hv]
    rw [radial_split (norm_nonneg x) hR.le _
      (fun s : ℝ ↦ s ^ 2 • (4 * π) • force x) (fun _ ↦ 0) (by fun_prop) continuous_const]
    · rw [intervalIntegral.integral_smul_const, integral_pow]
      norm_num
    · intro s hs hx
      rw [shell_force hs x hx.ne, ite_eq_left hx]
    · intro s hx
      have hs := (norm_nonneg x).trans_lt hx
      rw [shell_force hs x hx.ne', ite_eq_right hx.not_gt, smul_zero]
  · rw [ball_shells hR.le _ hp]
    change (∫ s in (0 : ℝ)..R, s ^ 2 * shell s x) = _
    rw [radial_split (norm_nonneg x) hR.le _ (fun s : ℝ ↦ (4 * π / ‖x‖) * s ^ 2)
      (fun s ↦ 4 * π * s) (by fun_prop) (by fun_prop)]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id]
      norm_num
    · intro s hs hx
      rw [shell_formula hs x hx.ne, max_eq_right hx.le, mul_comm]
    · intro s hx
      have hs := (norm_nonneg x).trans_lt hx
      rw [shell_formula hs x hx.ne', max_eq_left hx.le]
      field_simp

-- The interior and exterior potentials have the same differential on the sphere.
private lemma profile_regular {R k : ℝ} (hR : 0 < R) (E : V → V) (φ : V → ℝ)
    (Ei : ∀ x, ‖x‖ ≤ R → E x = (k / R ^ 3) • x)
    (Eo : ∀ x, R ≤ ‖x‖ → E x = (k / ‖x‖ ^ 3) • x)
    (Pi : ∀ x, ‖x‖ ≤ R → φ x = (k / (2 * R ^ 3)) * (3 * R ^ 2 - ‖x‖ ^ 2))
    (Po : ∀ x, R ≤ ‖x‖ → φ x = k * ‖x‖⁻¹) :
    ContDiff ℝ 1 φ ∧ ∀ x, E x = -gradient φ x := by
  have hc : Continuous E := by
    have he : E = fun x : V ↦ (k / max R ‖x‖ ^ 3) • x := by
      funext x
      rcases le_total ‖x‖ R with h | h
      · rw [max_eq_left h, Ei x h]
      · rw [max_eq_right h, Eo x h]
    rw [he]
    have hk : Continuous (fun x : V ↦ k / max R ‖x‖ ^ 3) :=
      continuous_const.div ((continuous_const.max continuous_norm).pow 3)
        (fun x ↦ pow_ne_zero _ (hR.trans_le (le_max_left _ ‖x‖)).ne')
    exact hk.smul continuous_id
  have hd (x : V) : HasFDerivAt φ (innerSL ℝ (-E x)) x := by
    let A := {y : V | ‖y‖ ≤ R}
    let B := {y : V | R ≤ ‖y‖}
    have hi : HasFDerivWithinAt φ (innerSL ℝ (-E x)) A x := by
      by_cases hx : x ∈ A
      · rw [Ei x hx]
        have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (3 * R ^ 2)).const_mul
          (k / (2 * R ^ 3))).hasFDerivWithinAt (s := A)
        have he : innerSL ℝ (-((k / R ^ 3) • x)) =
            (k / (2 * R ^ 3)) • -(2 • innerSL ℝ x) := by
          ext v
          simp [innerSL_apply_apply]
          ring
        rw [he]
        exact h.congr (fun y hy ↦ Pi y hy) (Pi x hx)
      · apply HasFDerivWithinAt.of_notMem_closure
        rwa [(isClosed_le continuous_norm continuous_const : IsClosed A).closure_eq]
    have ho : HasFDerivWithinAt φ (innerSL ℝ (-E x)) B x := by
      by_cases hx : x ∈ B
      · have hn : x ≠ 0 := norm_pos_iff.mp (hR.trans_le hx)
        have h := ((kernel_deriv x 0 hn).const_mul k).hasFDerivWithinAt (s := B)
        simp only [sub_zero] at h
        rw [Eo x hx, div_eq_mul_inv, ← smul_smul]
        change HasFDerivWithinAt φ (innerSL ℝ (-(k • force x))) B x
        have he : innerSL ℝ (-(k • force x)) = k • innerSL ℝ (-force x) := by simp
        rw [he]
        exact h.congr (fun y hy ↦ Po y hy) (Po x hx)
      · apply HasFDerivWithinAt.of_notMem_closure
        rwa [(isClosed_le continuous_const continuous_norm : IsClosed B).closure_eq]
    have hab : A ∪ B = univ := eq_univ_iff_forall.mpr fun y ↦ le_total ‖y‖ R
    exact (hab ▸ hi.union ho).hasFDerivAt_of_univ
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, (innerSL ℝ).continuous.comp hc.neg, hd⟩, ?_⟩
  intro x
  have hg : HasGradientAt φ (-E x) x := (hasGradientAt_iff_hasFDerivAt).2 (hd x)
  simp [hg.gradient]

/-- Let `R > 0`, `Q : ℝ` and `ε₀ > 0`, and work in `ℝ³` with the Euclidean structure and Lebesgue
measure. Let `ρ y = 3 * Q / (4 * π * R ^ 3)` if `‖y‖ ≤ R` and `ρ y = 0` otherwise. The Coulomb
field and potential of `ρ` are
`E x = (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)` and
`φ x = (1 / (4 * π * ε₀)) * ∫ y, ρ y / ‖x - y‖`. Both integrands are integrable for every `x`.
Then
`E x = (Q / (4 * π * ε₀ * R ^ 3)) • x` for `‖x‖ ≤ R`, `E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x` for
`‖x‖ ≥ R`, `φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)` for `‖x‖ ≤ R` and
`φ x = Q / (4 * π * ε₀ * ‖x‖)` for `‖x‖ ≥ R`; the two formulas agree on the sphere `‖x‖ = R`.
Moreover `φ` is continuously differentiable with `E x = -∇ φ x` everywhere.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 4-7, Eq. (4.39) (exterior field), and Section 5-7, Eq. (5.7)
(interior field). -/
public theorem uniformlyChargedBall_field {R Q ε₀ : ℝ} (hR : 0 < R) (hε : 0 < ε₀) :
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => if ‖y‖ ≤ R then 3 * Q / (4 * π * R ^ 3) else 0
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 / (4 * π * ε₀) * ∫ y, ρ y / ‖x - y‖
    (∀ x, Integrable (fun y => ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) ∧
      Integrable (fun y => ρ y / ‖x - y‖)) ∧
    (∀ x, ‖x‖ ≤ R → E x = (Q / (4 * π * ε₀ * R ^ 3)) • x) ∧
    (∀ x, R ≤ ‖x‖ → E x = (Q / (4 * π * ε₀ * ‖x‖ ^ 3)) • x) ∧
    (∀ x, ‖x‖ ≤ R → φ x = Q / (8 * π * ε₀ * R) * (3 - ‖x‖ ^ 2 / R ^ 2)) ∧
    (∀ x, R ≤ ‖x‖ → φ x = Q / (4 * π * ε₀ * ‖x‖)) ∧
    ContDiff ℝ 1 φ ∧ ∀ x, E x = -gradient φ x := by
  intro ρ E φ
  let c := 3 * Q / (4 * π * R ^ 3)
  let a := 1 / (4 * π * ε₀)
  let k := Q / (4 * π * ε₀)
  let B := closedBall (0 : V) R
  have hvec (x : V) : (fun y : V ↦ ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)) =
      B.indicator (fun y ↦ c • force (x - y)) := by
    funext y
    by_cases h : ‖y‖ ≤ R <;> simp [ρ, B, c, force, indicator, h]
  have hsca (x : V) : (fun y : V ↦ ρ y / ‖x - y‖) =
      B.indicator (fun y ↦ c * ‖x - y‖⁻¹) := by
    funext y
    by_cases h : ‖y‖ ≤ R <;> simp [ρ, B, c, indicator, div_eq_mul_inv, h]
  have Ev (x : V) : E x = a • c • ∫ y in B, force (x - y) := by
    change a • _ = _
    rw [hvec x, integral_indicator measurableSet_closedBall, integral_smul]
  have Pv (x : V) : φ x = a * (c * ∫ y in B, ‖x - y‖⁻¹) := by
    change a * _ = _
    rw [hsca x, integral_indicator measurableSet_closedBall, integral_const_mul]
  have hv (x : V) := ball_values hR x
  have Ei (x : V) (hx : ‖x‖ ≤ R) : E x = (k / R ^ 3) • x := by
    rw [Ev, (hv x).1, min_eq_left hx]
    by_cases hz : x = 0
    · simp [hz, force]
    simp only [force, smul_smul]
    congr 1
    dsimp [a, c, k]
    field_simp [norm_ne_zero_iff.mpr hz]
  have Eo (x : V) (hx : R ≤ ‖x‖) : E x = (k / ‖x‖ ^ 3) • x := by
    rw [Ev, (hv x).1, min_eq_right hx]
    simp only [force, smul_smul]
    congr 1
    dsimp [a, c, k]
    field_simp
  have Pi (x : V) (hx : ‖x‖ ≤ R) : φ x = (k / (2 * R ^ 3)) * (3 * R ^ 2 - ‖x‖ ^ 2) := by
    rw [Pv, (hv x).2, min_eq_left hx]
    dsimp [a, c, k]
    by_cases hz : x = 0
    · subst x
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        zero_div, mul_zero, zero_add, sub_zero]
      field_simp
    · field_simp [norm_ne_zero_iff.mpr hz]
      ring
  have Po (x : V) (hx : R ≤ ‖x‖) : φ x = k * ‖x‖⁻¹ := by
    rw [Pv, (hv x).2, min_eq_right hx]
    dsimp [a, c, k]
    field_simp
    ring
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_, ?_, profile_regular hR E φ Ei Eo Pi Po⟩
  · obtain ⟨hint, hpot⟩ := kernels_integrable R x
    rw [hvec, hsca, integrable_indicator_iff measurableSet_closedBall,
      integrable_indicator_iff measurableSet_closedBall]
    exact ⟨hint.smul c, hpot.const_mul c⟩
  · intro x hx
    rw [Ei x hx, div_div]
  · intro x hx
    rw [Eo x hx, div_div]
  · intro x hx
    rw [Pi x hx]
    dsimp [k]
    field_simp
    ring
  · intro x hx
    rw [Po x hx]
    dsimp [k]
    ring

end WantedExt.Physics
