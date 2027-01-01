/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Excess
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Tactic.Ring

/-!
# Gradient representatives on a flat patch

The averaging windows are translates of a single ball or half-ball. For two nearby centers
the window with the higher center lies inside an enlarged copy of the lower one. The same
inclusion compares interior starting data against the limiting gradient at the flat boundary.
-/

open Filter Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology InnerProduct Pointwise
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
open MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet
open MathlibExt.Analysis.PDE.DirichletRegularity.Excess

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Regularity

variable {d : ℕ} {x y n a : E d} {U : Set (E d)} {u : Jet d} {r s : ℝ}

private def window (x n : E d) (r : ℝ) := (fun y => y - x) ⁻¹' patch n r

private lemma window_open (x n : E d) (r : ℝ) : IsOpen (window x n r) :=
  (open_patch n r).preimage (continuous_id.sub continuous_const)

private lemma window_ball (x : E d) (r : ℝ) : window x 0 r = ball x r := by
  ext y
  simp [window, patch, dist_eq_norm]

private lemma window_sub (x n : E d) (r : ℝ) : window x n r ⊆ ball x r :=
  fun _ hx => mem_ball.mpr (by rw [dist_eq_norm]; exact hx.1)

private lemma finite_window (x n : E d) (r : ℝ) : volume (window x n r) ≠ ⊤ :=
  ((measure_mono (window_sub x n r)).trans_lt measure_ball_lt_top).ne

private lemma window_measure (x n : E d) (r : ℝ) :
    volume (window x n r) = volume (patch n r) :=
  (measurePreserving_sub_right volume x).measure_preimage
    (open_patch _ _).measurableSet.nullMeasurableSet

private lemma window_pos (x n : E d) (hr : 0 < r) : 0 < scale (window x n r) := by
  unfold scale
  rw [measureReal_def, window_measure]
  exact scale_pos n hr

private lemma window_scale (x n : E d) (hr : 0 < r) :
    scale (window x n r) = √(r ^ d) * scale (patch n 1) := by
  have he : scale (window x n r) = scale (patch n r) := by
    simp only [scale, measureReal_def, window_measure]
  rw [he, ← scale_mul n 1 hr, mul_one]

private lemma window_inside (h : ⟪n, x⟫ ≤ ⟪n, y⟫) (hxy : r + dist y x ≤ s) :
    window y n r ⊆ window x n s := by
  intro z hz
  have hb := mem_ball.mp (ball_subset_ball' hxy (window_sub _ _ _ hz))
  rw [dist_eq_norm] at hb
  refine ⟨hb, hz.2.imp_right ?_⟩
  intro hpos
  rw [inner_sub_right] at hpos ⊢
  linarith

private lemma compare_region {S T : Set (E d)} (hT : volume T ≠ ⊤)
    (ht : 0 < scale T) (h : S ⊆ T) (u : Jet d) (a : E d) :
    error u S a ≤ scale T / scale S * error u T a := by
  apply (smaller_error u hT h a).trans_eq
  rw [error]
  field_simp

private lemma window_bound (u : Jet d) (x n : E d) (r : ℝ) :
    error u (window x n r) 0 ≤ ‖u.snd‖ / scale (window x n r) := by
  rw [error, Lp.norm_def, ← toReal_eLpNorm]
  simp only [sub_zero]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)) (Real.sqrt_nonneg _)

private lemma translate_gradient (ho : IsOpen U) (hc : IsCompact (closure U))
    (hu : u ∈ zeroTrace U) (x : E d) :
    ∃ v ∈ zeroTrace ((fun y => y + x) ⁻¹' U),
      (⇑v.fst =ᵐ[volume] fun y => u.fst (y + x)) ∧ (⇑v.snd =ᵐ[volume] fun y => u.snd (y + x)) := by
  have hs : ContDiff ℝ 3 (Homeomorph.addRight x) := contDiff_id.add contDiff_const
  obtain ⟨v, hv, he, hg⟩ := pullback hu ho hc hs (measurePreserving_add_right volume x)
  refine ⟨v, hv, he, hg.trans ?_⟩
  filter_upwards with y
  have hd : fderiv ℝ (Homeomorph.addRight x) y = ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).add_const x).fderiv
  rw [hd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  rfl

private lemma translate_error {v : Jet d} (hv : ⇑v.snd =ᵐ[volume] fun y => u.snd (y + x))
    (a n : E d) (r : ℝ) : error v (patch n r) a = error u (window x n r) a := by
  have hp : (fun y => y + x) ⁻¹' window x n r = patch n r := by ext; simp [window]
  have hm := (measurePreserving_add_right volume x).restrict_preimage
    (window_open x n r).measurableSet
  rw [hp] at hm
  have he : (fun y => v.snd y - a) =ᵐ[volume.restrict (patch n r)]
      ((fun y => u.snd y - a) ∘ (fun y => y + x)) := by
    filter_upwards [ae_restrict_of_ae hv] with y hy
    rw [hy, Function.comp_apply]
  have hs : AEStronglyMeasurable (fun y => u.snd y - a) (volume.restrict (window x n r)) :=
    ((Lp.memLp u.snd).aestronglyMeasurable.sub aestronglyMeasurable_const).restrict
  rw [error, error, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae he,
    eLpNorm_comp_measurePreserving hs hm]
  simp only [scale, measureReal_def, window_measure]

private lemma translate_equation {v : Jet d} {B : E d → E d →L[ℝ] E d} {F : E d → E d}
    {b : E d → ℝ} (hv : ⇑v.snd =ᵐ[volume] fun y => u.snd (y + x))
    (he : ∀ z ∈ zeroTrace (window x n r),
      (∫ y, ⟪B y (u.snd y) - F y, z.snd y⟫) = ∫ y, b y * z.fst y) :
    ∀ z ∈ zeroTrace (patch n r),
      (∫ y, ⟪B (y + x) (v.snd y) - F (y + x), z.snd y⟫) = ∫ y, b (y + x) * z.fst y := by
  intro z hz
  have hc : IsCompact (closure (patch n r)) := (isCompact_closedBall 0 r).closure_of_subset
    (fun y hy => mem_closedBall_zero_iff.mpr hy.1.le)
  obtain ⟨w, hw, hwv, hwg⟩ := translate_gradient (open_patch n r) hc hz (-x)
  have hw' : w ∈ zeroTrace (window x n r) := by simpa [window, sub_eq_add_neg] using hw
  have h := he w hw'
  rw [← integral_add_right_eq_self (fun y => ⟪B y (u.snd y) - F y, w.snd y⟫) x,
    ← integral_add_right_eq_self (fun y => b y * w.fst y) x] at h
  have hm := (measurePreserving_add_right volume x).quasiMeasurePreserving
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [hv, hm.ae hwg] with y hy hwy
    rw [hy, hwy, add_neg_cancel_right]
  · filter_upwards [hm.ae hwv] with y hwy
    rw [hwy, add_neg_cancel_right]

private lemma holder_ordered {R H : ℝ} {g : E d → E d}
    (h : ⟪n, x⟫ ≤ ⟪n, y⟫) (hxy : dist y x ≤ R / 2)
    (he : ∀ z ∈ U, ∀ s ∈ Ioc 0 R, error u (window z n s) (g z) ≤ H * √s)
    (hx : x ∈ U) (hy : y ∈ U) :
    ‖g x - g y‖ ≤ (√((2 : ℝ) ^ d) * √2 + 1) * H * √(dist x y) := by
  by_cases hne : x = y
  · simp [hne]
  let t := dist x y
  have ht : 0 < t := dist_pos.mpr hne
  have ht2 : 0 < 2 * t := by positivity
  rw [dist_comm] at hxy
  have hr : 2 * t ≤ R := by unfold t; linarith
  have hsub : window y n t ⊆ window x n (2 * t) :=
    window_inside h (by rw [dist_comm]; change t + t ≤ 2 * t; linarith)
  have hs := compare_region (finite_window _ _ _) (window_pos x n ht2) hsub u (g x)
  have hratio : scale (window x n (2 * t)) / scale (window y n t) = √((2 : ℝ) ^ d) := by
    have hp := scale_pos n one_pos
    rw [window_scale _ _ ht2, window_scale _ _ ht, mul_pow, Real.sqrt_mul (by positivity)]
    field_simp
  rw [hratio] at hs
  have h1 := hs.trans (mul_le_mul_of_nonneg_left (he _ hx _ ⟨ht2, hr⟩) (Real.sqrt_nonneg _))
  have h2 := he _ hy t ⟨ht, by linarith⟩
  refine (constants_bound (finite_window _ _ _) (window_pos y n ht) u (g x) (g y)).trans
    ((add_le_add h1 h2).trans_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold t
  ring

private lemma holder {R H : ℝ} {g : E d → E d}
    (he : ∀ z ∈ U, ∀ s ∈ Ioc 0 R, error u (window z n s) (g z) ≤ H * √s)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : dist x y ≤ R / 2) :
    ‖g x - g y‖ ≤ (√((2 : ℝ) ^ d) * √2 + 1) * H * √(dist x y) := by
  rcases le_total ⟪n, x⟫ ⟪n, y⟫ with h | h
  · exact holder_ordered h (by rwa [dist_comm]) he hx hy
  · rw [norm_sub_rev, dist_comm]
    exact holder_ordered h hxy he hy hx

private lemma error_to_mean (u : Jet d) (x n a : E d) (hr : 0 < r) :
    ⨍ y in window x n r, ‖u.snd y - a‖ ≤ error u (window x n r) a := by
  let s := window x n r
  have ht := finite_window x n r
  have hp : 0 < volume.real s := Real.sqrt_pos.mp (window_pos x n hr)
  have hn : volume s ≠ 0 := by intro h; simp [measureReal_def, h] at hp
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr ht⟩
  have hm : MemLp (fun y => u.snd y - a) 2 (volume.restrict s) :=
    ((Lp.memLp _).mono_measure Measure.restrict_le_self).sub (memLp_const _)
  rw [error_eq u ht]
  apply (Real.le_sqrt (average_nonneg fun _ => norm_nonneg _)
    (average_nonneg fun _ => sq_nonneg _)).mpr
  exact (convexOn_pow 2).map_set_average_le (by fun_prop) isClosed_Ici hn ht
    (Eventually.of_forall fun _ => norm_nonneg _) (hm.norm.integrable (by norm_num))
    hm.norm.integrable_sq

private lemma window_ratio (x n : E d) (hr : 0 < r) :
    volume.real (closedBall x r) / volume.real (window x n r) =
      volume.real (ball (0 : E d) 1) / volume.real (patch n 1) := by
  have hs := window_scale x n hr
  have he : volume.real (window x n r) = r ^ d * volume.real (patch n 1) := by
    rw [← Real.sq_sqrt (measureReal_nonneg : 0 ≤ volume.real (window x n r))]
    change scale (window x n r) ^ 2 = _
    rw [hs, mul_pow, Real.sq_sqrt (by positivity), scale, Real.sq_sqrt measureReal_nonneg]
  rw [Measure.addHaar_real_closedBall _ _ hr.le, finrank_euclideanSpace_fin, he,
    mul_div_mul_left _ _ (pow_pos hr d).ne']

private lemma mean_bound (u : Jet d) (x n a : E d) (hr : 0 < r) :
    ‖u.snd x - a‖ ≤ (volume.real (ball (0 : E d) 1) / volume.real (patch n 1)) *
      (⨍ y in closedBall x r, ‖u.snd y - u.snd x‖) + error u (window x n r) a := by
  let s := window x n r
  have ht := finite_window x n r
  have hp : 0 < volume.real s := Real.sqrt_pos.mp (window_pos x n hr)
  have hn : volume s ≠ 0 := by intro h; simp [measureReal_def, h] at hp
  have hb : 0 < volume.real (closedBall x r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  have hsub : s ⊆ closedBall x r := (window_sub x n r).trans ball_subset_closedBall
  have hu (z : E d) : IntegrableOn (fun y => ‖u.snd y - z‖) (closedBall x r) :=
    ((((Lp.memLp u.snd).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall _ _)).sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have h1 := (hu (u.snd x)).mono_set hsub
  have h2 := (hu a).mono_set hsub
  have hi : (∫ _ in s, ‖u.snd x - a‖) ≤ ∫ y in s, ‖u.snd y - u.snd x‖ + ‖u.snd y - a‖ := by
    apply integral_mono (integrableOn_const ht) (h1.add h2)
    intro y
    exact (norm_sub_le_norm_sub_add_norm_sub _ (u.snd y) _).trans_eq
      (by rw [norm_sub_rev (u.snd x)]; rfl)
  rw [setIntegral_const, smul_eq_mul, integral_add h1 h2] at hi
  have hle := setIntegral_mono_set (hu (u.snd x))
    (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hsub hx)
  apply le_trans _ (add_le_add le_rfl (error_to_mean u x n a hr))
  rw [← window_ratio x n hr, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  apply (mul_le_mul_iff_right₀ hp).mp
  apply hi.trans
  exact (add_le_add hle le_rfl).trans_eq (by unfold s at *; field_simp)

private lemma agree {R H : ℝ} (hr : 0 < R) {g : E d → E d}
    (he : ∀ z ∈ U, ∀ s ∈ Ioc 0 R, error u (window z n s) (g z) ≤ H * √s) :
    ∀ᵐ x, x ∈ U → u.snd x = g x := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub
    ((Lp.memLp u.snd).locallyIntegrable (by norm_num))] with x hx hxU
  have ha := hx.comp (Besicovitch.tendsto_filterAt volume x)
  let D := volume.real (ball (0 : E d) 1) / volume.real (patch n 1)
  have ht := (ha.const_mul D).add (((Real.continuous_sqrt.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).const_mul H)
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at ht
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hr] with t h
  exact (mean_bound u x n (g x) h.1).trans (add_le_add le_rfl (he x hxU t ⟨h.1, h.2.le⟩))

private def Estimate (u : Jet d) (x n : E d) (r M P : ℝ) : Prop :=
  ∀ a : E d, (n ≠ 0 → a ∈ ℝ ∙ n) → ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧
    dist a c ≤ P * (error u (window x n r) a + √r * (‖a‖ + M)) ∧
    ∀ s ∈ Ioc 0 r, error u (window x n s) c ≤
      P * (error u (window x n r) a + √r * (‖a‖ + M)) * √(s / r)

private lemma centered (hd : 0 < d) {L α K : ℝ} (hL : 0 < L) (hα : 0 < α) (hK : 0 ≤ K) :
    ∃ R P : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < P ∧ ∀ (U : Set (E d)) (u : Jet d)
      (x n : E d) (r M : ℝ) (B : E d → E d →L[ℝ] E d) (b : E d → ℝ) (F : E d → E d),
      IsOpen U → IsCompact (closure U) → u ∈ zeroTrace U → r ∈ Ioc 0 R → 0 ≤ M →
      (∀ y ∈ ball x r, y ∈ U ↔ n = 0 ∨ 0 < ⟪n, y - x⟫) →
      (∃ S : E d ≃L[ℝ] E d, ‖(S : E d →L[ℝ] E d)‖ ≤ L ∧ ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L ∧
        B x = (S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) →
      (∀ v, α * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫) → ContinuousOn B (window x n r) →
      (∀ y ∈ window x n r, ‖B x - B y‖ ≤ K * √(dist y x)) →
      AEStronglyMeasurable b (volume.restrict (window x n r)) →
      (∀ᵐ y ∂volume.restrict (window x n r), ‖b y‖ ≤ M) → ContinuousOn F (window x n r) →
      (∀ y ∈ window x n r, ‖F y - F x‖ ≤ M * √(dist y x)) →
      (∀ z ∈ zeroTrace (window x n r),
        (∫ y, ⟪B y (u.snd y) - F y, z.snd y⟫) = ∫ y, b y * z.fst y) →
      Estimate u x n r M P := by
  obtain ⟨R, P, hR, hR1, hP, h⟩ := approximation hd hL hα hK
  refine ⟨R, P, hR, hR1, hP, ?_⟩
  rintro U u x n r M B b F ho hc hu hr hM hU ⟨S, hs, hi, heq⟩ hell hB hD hb hm hF hG he a ha
  obtain ⟨v, hv, _, hg⟩ := translate_gradient ho hc hu x
  let t := fun y => y + x
  have hp : t ⁻¹' window x n r = patch n r := by ext; simp [t, window]
  have ht : MapsTo t (patch n r) (window x n r) := fun y hy => show y ∈ t ⁻¹' window x n r by
    rwa [hp]
  have hm' := (measurePreserving_add_right volume x).restrict_preimage
    (window_open x n r).measurableSet
  change MeasurePreserving t (volume.restrict (t ⁻¹' window x n r)) _ at hm'
  rw [hp] at hm'
  have hU' : ∀ y, ‖y‖ < r → (y ∈ t ⁻¹' U ↔ n = 0 ∨ 0 < ⟪n, y⟫) := by
    intro y hy
    have hxy : y + x ∈ ball x r := by simpa [mem_ball, dist_eq_norm] using hy
    simpa only [mem_preimage, t, add_sub_cancel_right] using hU _ hxy
  have hcont : Continuous t := continuous_id.add continuous_const
  have hD' : ∀ y ∈ patch n r, ‖B x - (B ∘ t) y‖ ≤ K * √‖y‖ := by
    intro y hy
    simpa [t, dist_eq_norm] using hD _ (ht hy)
  have hG' : ∀ y ∈ patch n r, ‖(F ∘ t) y - (F ∘ t) 0‖ ≤ M * √‖y‖ := by
    intro y hy
    simpa [t, dist_eq_norm] using hG _ (ht hy)
  rw [heq] at hell hD'
  obtain ⟨c, hn, hd', he'⟩ := h S hs hi hell (t ⁻¹' U) v n a r M (B ∘ t) (b ∘ t) (F ∘ t)
    hr hM hv hU' (hB.comp hcont.continuousOn ht) hD' (hb.comp_measurePreserving hm')
    (hm'.quasiMeasurePreserving.ae hm) (hF.comp hcont.continuousOn ht) hG'
    (translate_equation hg he) ha
  simp_rw [translate_error hg] at hd' he'
  exact ⟨c, hn, hd', he'⟩

private lemma ratio_double (x y n m : E d) (hr : 0 < r) :
    scale (window x n (2 * r)) / scale (window y m r) =
      √((2 : ℝ) ^ d) * scale (patch n 1) / scale (patch m 1) := by
  have h1 := scale_pos m one_pos
  rw [window_scale _ _ (by positivity : 0 < 2 * r), window_scale _ _ hr, mul_pow,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ d)]
  field_simp

private lemma compare_double (x y n m : E d) (hr : 0 < r)
    (h : window y m r ⊆ window x n (2 * r)) (u : Jet d) (a : E d) :
    error u (window y m r) a ≤ (√((2 : ℝ) ^ d) * scale (patch n 1) / scale (patch m 1)) *
      error u (window x n (2 * r)) a := by
  rw [← ratio_double x y n m hr]
  exact compare_region (finite_window _ _ _) (window_pos _ _ (by positivity)) h u a

/-- The closed ball about zero of radius `R`, cut to the nonnegative half-space of normal
`n`. When `n = 0` this is the full closed ball. -/
@[expose] public def cap (n : E d) (R : ℝ) : Set (E d) :=
  {x | ‖x‖ ≤ R ∧ 0 ≤ ⟪n, x⟫}

private lemma boundary_start {R M P N : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hM : M ≤ N) (hN : ‖u.snd‖ ≤ N) (he : Estimate u x n R M P) :
    ∃ a : E d, (n ≠ 0 → a ∈ ℝ ∙ n) ∧
      ‖a‖ ≤ (P * ((scale (patch n R))⁻¹ + √R)) * N ∧
      ∀ s ∈ Ioc 0 R, error u (window x n s) a ≤
        (P * ((scale (patch n R))⁻¹ + √R) / √R) * N * √s := by
  obtain ⟨a, ha, hd, hh⟩ := he 0 (fun _ => Submodule.zero_mem _)
  rw [dist_zero_left] at hd
  have hp := scale_pos n hR
  have hs : scale (window x n R) = scale (patch n R) := by
    simp only [scale, measureReal_def, window_measure]
  have hb := window_bound u x n R
  rw [hs] at hb
  have hle : P * (error u (window x n R) 0 + √R * (‖(0 : E d)‖ + M)) ≤
      P * ((scale (patch n R))⁻¹ + √R) * N := by
    rw [norm_zero, zero_add, mul_assoc, add_mul, inv_mul_eq_div]
    gcongr
    exact hb.trans (div_le_div_of_nonneg_right hN hp.le)
  refine ⟨a, ha, hd.trans hle, fun s hs => (hh s hs).trans ?_⟩
  rw [Real.sqrt_div hs.1.le]
  exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ √s / √R)).trans_eq (by ring)

private def ratio (n m : E d) := √((2 : ℝ) ^ d) * scale (patch n 1) / scale (patch m 1)

private lemma ratio_pos (n m : E d) : 0 < ratio n m :=
  div_pos (mul_pos (by positivity) (scale_pos n one_pos)) (scale_pos m one_pos)

private lemma project (hn : ‖n‖ = 1) (hx : 0 < ⟪n, x⟫) :
    ∃ p : E d, ⟪n, p⟫ = 0 ∧ dist x p = ⟪n, x⟫ ∧ ‖p‖ ≤ 2 * ‖x‖ ∧
      window x 0 ⟪n, x⟫ ⊆ window p n (2 * ⟪n, x⟫) := by
  let p := x - ⟪n, x⟫ • n
  have hp : ⟪n, p⟫ = 0 := by
    simp [p, inner_sub_right, real_inner_smul_right, hn]
  have he : dist x p = ⟪n, x⟫ := by
    rw [dist_eq_norm, show x - p = _ from sub_sub_cancel x (⟪n, x⟫ • n), norm_smul,
      Real.norm_of_nonneg hx.le, hn, mul_one]
  have hle : ⟪n, x⟫ ≤ ‖x‖ := (le_abs_self _).trans (by simpa [hn] using abs_real_inner_le_norm n x)
  refine ⟨p, hp, he, ?_, ?_⟩
  · have h' := dist_triangle p x 0
    rw [dist_comm p x, he, dist_zero_right, dist_zero_right] at h'
    linarith
  · rw [window_ball]
    intro y hy
    have hd := mem_ball.mp hy
    have hl : |⟪n, x - y⟫| ≤ dist y x := by
      rw [dist_comm, dist_eq_norm]
      simpa [hn] using abs_real_inner_le_norm n (x - y)
    rw [inner_sub_right] at hl
    constructor
    · rw [← dist_eq_norm]; linarith [dist_triangle y x p]
    · right
      rw [inner_sub_right, hp]; linarith [(abs_le.mp hl).2]

private lemma interior_start {t R M P N D J : ℝ} {p : E d}
    (ht : 0 < t) (htr : t ≤ R / 2) (hR : R ≤ 1) (hP : 0 < P) (hN : 0 ≤ N)
    (hM : M ≤ N) (hD : 0 ≤ D) (hJ : 0 ≤ J) (ha : ‖a‖ ≤ D * N)
    (hpa : ∀ s ∈ Ioc 0 R, error u (window p n s) a ≤ J * N * √s)
    (hsub : window x 0 t ⊆ window p n (2 * t)) (he : Estimate u x 0 t M P) :
    let C := P * (ratio n 0 * J * √2 + (D + 1))
    ∃ c : E d, dist a c ≤ C * N * √t ∧ ‖c‖ ≤ (D + C) * N ∧
      ∀ s ∈ Ioc 0 t, error u (window x 0 s) c ≤ C * N * √s := by
  intro C
  have hratio := ratio_pos n 0
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨c, _, hd, hh⟩ := he a (by simp)
  have h1 := compare_double p x n 0 ht hsub u a
  have h2 := hpa (2 * t) ⟨by positivity, by linarith⟩
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hratio.le)
  have hb : P * (error u (window x 0 t) a + √t * (‖a‖ + M)) ≤ C * N * √t := by
    apply (mul_le_mul_of_nonneg_left (add_le_add h3 (mul_le_mul_of_nonneg_left
      (add_le_add ha hM) (Real.sqrt_nonneg t))) hP.le).trans_eq
    unfold C ratio
    ring
  refine ⟨c, hd.trans hb, ?_, fun s hs => (hh _ hs).trans ?_⟩
  · have hle : √t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    have h := (hd.trans hb).trans (mul_le_of_le_one_right (by positivity) hle)
    rw [dist_comm, dist_eq_norm] at h
    linarith [norm_sub_norm_le c a]
  · apply (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans_eq
    rw [Real.sqrt_div hs.1.le]; field_simp

private lemma interior_windows {t R N C J : ℝ} {p c : E d}
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hpa : ⟪n, p⟫ = 0)
    (hx : ⟪n, x⟫ = t) (hp : dist x p = t) (hd : dist a c ≤ C * N * √t)
    (hb : ∀ s ∈ Ioc 0 R, error u (window p n s) a ≤ J * N * √s)
    (hi : ∀ s ∈ Ioc 0 t, error u (window x 0 s) c ≤ C * N * √s) :
    ∀ s ∈ Ioc 0 (R / 2), error u (window x n s) c ≤
      max (scale (patch (0 : E d) 1) / scale (patch n 1) * C)
        (ratio n n * J * √2 + C) * N * √s := by
  intro s hs
  have hs' := hs.1
  by_cases h : s ≤ t
  · have hsub : window x n s ⊆ window x 0 s := by rw [window_ball]; exact window_sub _ _ _
    have h0 := compare_region (finite_window _ _ _) (window_pos _ _ hs') hsub u c
    rw [window_scale x 0 hs', window_scale x n hs', mul_div_mul_left _ _ (by positivity)] at h0
    have hz := scale_pos n one_pos
    have hz' := scale_pos (0 : E d) one_pos
    apply (h0.trans (mul_le_mul_of_nonneg_left (hi _ ⟨hs.1, h⟩) (by positivity))).trans
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN)
      (Real.sqrt_nonneg _)
  · have hle : t ≤ s := (not_le.mp h).le
    have hsub : window x n s ⊆ window p n (2 * s) :=
      window_inside (by linarith [show 0 ≤ dist x p from dist_nonneg]) (by linarith)
    have h1 := compare_double p x n n hs.1 hsub u a
    have h2 := hb (2 * s) ⟨by positivity, by linarith [hs.2]⟩
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (ratio_pos n n).le)
    rw [dist_eq_norm] at hd
    have h4 := hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (mul_nonneg hC hN))
    refine (shift_error (finite_window _ _ _) (window_pos x n hs') u a c).trans
      ((add_le_add h3 h4).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hN) (Real.sqrt_nonneg _))
    unfold ratio
    exact le_of_eq (by ring)

private lemma all_windows (n : E d) (hn : n = 0 ∨ ‖n‖ = 1) {R P : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) (hP : 0 < P) :
    ∃ W : ℝ, 0 < W ∧ ∀ (u : Jet d) (M N : ℝ), M ≤ N → ‖u.snd‖ ≤ N →
      (∀ p, ‖p‖ ≤ R → ⟪n, p⟫ = 0 → Estimate u p n R M P) →
      (∀ x, ‖x‖ ≤ R / 2 → 0 < ⟪n, x⟫ → Estimate u x 0 ⟪n, x⟫ M P) →
      ∀ x ∈ cap n (R / 2), ∃ c : E d, ‖c‖ ≤ W * N ∧
        (⟪n, x⟫ = 0 → n ≠ 0 → c ∈ ℝ ∙ n) ∧
        ∀ s ∈ Ioc 0 (R / 2), error u (window x n s) c ≤ W * N * √s := by
  let D := P * ((scale (patch n R))⁻¹ + √R)
  let J := D / √R
  let C := P * (ratio n 0 * J * √2 + (D + 1))
  let Q := max (scale (patch (0 : E d) 1) / scale (patch n 1) * C) (ratio n n * J * √2 + C)
  have hp := scale_pos n hR
  have hratio := ratio_pos n 0
  have hD : 0 < D := by unfold D; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hC : 0 < C := by unfold C; positivity
  let W := max (max D J) (max (D + C) Q)
  have hDW : D ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hJW : J ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have hDCW : D + C ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hQW : Q ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨W, hD.trans_le hDW, ?_⟩
  intro u M N hM hG hb hi x hx
  have hN := (norm_nonneg _).trans hG
  change ‖x‖ ≤ R / 2 ∧ 0 ≤ ⟪n, x⟫ at hx
  rcases hx.2.eq_or_lt with h0 | ht
  · obtain ⟨c, hc, hnorm, he⟩ := boundary_start hR hP hM hG (hb x (by linarith [hx.1]) h0.symm)
    refine ⟨c, hnorm.trans (mul_le_mul_of_nonneg_right hDW hN), fun _ => hc, fun s hs => ?_⟩
    exact (he s ⟨hs.1, by linarith [hs.2]⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJW hN) (Real.sqrt_nonneg _))
  · have hn1 := hn.resolve_left (by intro h; simp [h] at ht)
    obtain ⟨p, hp0, hxp, hp', hsub⟩ := project hn1 ht
    obtain ⟨a, _, ha, he⟩ := boundary_start hR hP hM hG (hb p (by linarith [hx.1]) hp0)
    have ht' : ⟪n, x⟫ ≤ R / 2 := by
      exact (le_abs_self _).trans ((abs_real_inner_le_norm n x).trans (by simpa [hn1] using hx.1))
    obtain ⟨c, hd, hc, he'⟩ := interior_start ht ht' hR1 hP hN hM hD.le hJ.le ha he hsub
      (hi x hx.1 ht)
    refine ⟨c, hc.trans (mul_le_mul_of_nonneg_right hDCW hN), fun h => (ht.ne' h).elim,
      fun s hs => ?_⟩
    exact (interior_windows hN hC.le hp0 rfl hxp hd he he' s hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQW hN) (Real.sqrt_nonneg _))

/-- Inclusion of the test domains gives inclusion of their closed graphs. -/
public lemma graph_mono {V : Set (E d)} (h : V ⊆ U) (hu : u ∈ zeroTrace V) :
    u ∈ zeroTrace U := by
  refine closure_mono (s := (testGraph V : Set (Jet d)))
    (t := (testGraph U : Set (Jet d))) ?_ hu
  rintro z ⟨g, hg, hv, hd⟩
  exact ⟨g, ⟨hg.1, hg.2.1, hg.2.2.trans h⟩, hv, hd⟩

private lemma boundary_region {R : ℝ} (hx : ‖x‖ ≤ R) (h0 : ⟪n, x⟫ = 0)
    (hU : ∀ y, ‖y‖ < 2 * R → (y ∈ U ↔ n = 0 ∨ 0 < ⟪n, y⟫)) :
    (∀ y ∈ ball x R, y ∈ U ↔ n = 0 ∨ 0 < ⟪n, y - x⟫) ∧
      window x n R ⊆ U ∩ cap n (2 * R) := by
  have he (y : E d) (hy : y ∈ ball x R) : ‖y‖ < 2 * R := by
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_sub_norm_le y x]
  refine ⟨fun y hy => by rw [hU _ (he y hy), inner_sub_right, h0, sub_zero], ?_⟩
  intro y hy
  have h := he y (window_sub _ _ _ hy)
  have h' : n = 0 ∨ 0 < ⟪n, y⟫ := by
    have ha := hy.2
    rw [inner_sub_right, h0, sub_zero] at ha
    exact ha
  exact ⟨(hU _ h).mpr h', h.le, h'.elim (fun e => by simp [e]) (fun e => e.le)⟩

private lemma interior_region {R : ℝ} (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ R / 2)
    (hU : ∀ y, ‖y‖ < 2 * R → (y ∈ U ↔ n = 0 ∨ 0 < ⟪n, y⟫)) :
    (∀ y ∈ ball x ⟪n, x⟫, y ∈ U ↔ (0 : E d) = 0 ∨ 0 < ⟪(0 : E d), y - x⟫) ∧
      window x 0 ⟪n, x⟫ ⊆ U ∩ cap n (2 * R) := by
  have h (y : E d) (hy : y ∈ ball x ⟪n, x⟫) : y ∈ U ∩ cap n (2 * R) := by
    rw [mem_ball, dist_eq_norm] at hy
    have hle : ⟪n, x⟫ ≤ ‖x‖ :=
      (le_abs_self _).trans (by simpa [hn] using abs_real_inner_le_norm n x)
    have hlt : ‖y‖ < 2 * R := by linarith [norm_sub_norm_le y x, norm_nonneg x]
    have hp : 0 < ⟪n, y⟫ := by
      have h1 := (abs_real_inner_le_norm n (y - x))
      rw [hn, one_mul, inner_sub_right, abs_le] at h1
      linarith [h1.1]
    exact ⟨(hU _ hlt).mpr (Or.inr hp), hlt.le, hp.le⟩
  rw [window_ball]
  exact ⟨fun y hy => iff_of_true (h _ hy).1 (Or.inl rfl), fun _ hy => h _ hy⟩

/-- A uniform local gradient estimate on balls and flat half-balls. Assume `d > 0`, the
normal is zero or unit, and the matrix on `cap n (2 r)` has the form `S S†` with the norms
of `S` and `S⁻¹` at most `L > 0`, ellipticity at least `α > 0`, and square-root modulus `K ≥ 0`.
For `0 < r ≤ R`, let a zero-trace pair on a bounded open set `U` agreeing with the prescribed
side in the radius `2 r` ball solve the weak equation on that patch. Assume the scalar load is
measurable and bounded by `M ≥ 0` almost everywhere on `U`, and the continuous vector load
has square-root modulus `M` on `cap n (2 r)`. Then the gradient
agrees almost everywhere on `cap n (r/8)` with a representative bounded there and Hölder of
exponent one half, normal on the flat face. Both estimates are linear in `‖u.snd‖ + M`. -/
public theorem gradient_estimate (hd : 0 < d) (n : E d) (hn : n = 0 ∨ ‖n‖ = 1)
    {L α K : ℝ} (hL : 0 < L) (hα : 0 < α) (hK : 0 ≤ K) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R, ∃ C > (0 : ℝ), ∀ (U : Set (E d)) (u : Jet d)
      (B : E d → E d →L[ℝ] E d) (b : E d → ℝ) (F : E d → E d) (M : ℝ),
      IsOpen U → IsCompact (closure U) → u ∈ zeroTrace U → 0 ≤ M →
      (∀ y, ‖y‖ < 2 * r → (y ∈ U ↔ n = 0 ∨ 0 < ⟪n, y⟫)) →
      (∀ x ∈ cap n (2 * r), ∃ S : E d ≃L[ℝ] E d, ‖(S : E d →L[ℝ] E d)‖ ≤ L ∧
        ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L ∧ B x = (S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) →
      (∀ x ∈ cap n (2 * r), ∀ v, α * ‖v‖ ^ 2 ≤ ⟪B x v, v⟫) →
      ContinuousOn B (cap n (2 * r)) →
      (∀ x ∈ cap n (2 * r), ∀ y ∈ cap n (2 * r), ‖B x - B y‖ ≤ K * √(dist y x)) →
      AEStronglyMeasurable b (volume.restrict U) → (∀ᵐ y ∂volume.restrict U, ‖b y‖ ≤ M) →
      ContinuousOn F (cap n (2 * r)) →
      (∀ x ∈ cap n (2 * r), ∀ y ∈ cap n (2 * r), ‖F y - F x‖ ≤ M * √(dist y x)) →
      (∀ z ∈ zeroTrace (patch n (2 * r)),
        (∫ y, ⟪B y (u.snd y) - F y, z.snd y⟫) = ∫ y, b y * z.fst y) →
      ∃ g : E d → E d, (∀ᵐ x, x ∈ cap n (r / 8) → u.snd x = g x) ∧
        (∀ x ∈ cap n (r / 8), ‖g x‖ ≤ C * (‖u.snd‖ + M) ∧
          (⟪n, x⟫ = 0 → n ≠ 0 → g x ∈ ℝ ∙ n)) ∧
        ∀ x ∈ cap n (r / 8), ∀ y ∈ cap n (r / 8),
          ‖g x - g y‖ ≤ C * (‖u.snd‖ + M) * √(dist x y) := by
  obtain ⟨R, P, hR, hR1, hP, hh⟩ := centered hd hL hα hK
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨W, hW, hw⟩ := all_windows n hn hr.1 (hr.2.trans hR1) hP
  let J := √((2 : ℝ) ^ d) * √2 + 1
  refine ⟨max W (J * W), lt_of_lt_of_le hW (le_max_left _ _), ?_⟩
  intro U u B b F M ho hc hu hM hU hS hell hB hD hb hm hF hG he
  have hloc (x m : E d) (t : ℝ) (ht : t ∈ Ioc 0 r) (hx : x ∈ cap n (2 * r))
      (hg : (∀ y ∈ ball x t, y ∈ U ↔ m = 0 ∨ 0 < ⟪m, y - x⟫) ∧
        window x m t ⊆ U ∩ cap n (2 * r)) (hnorm : ‖x‖ + t ≤ 2 * r) : Estimate u x m t M P := by
    have hpatch : window x m t ⊆ patch n (2 * r) := by
      intro z hz
      have hz' : ‖z - x‖ < t := hz.1
      have hlt : ‖z‖ < 2 * r := by linarith [norm_sub_norm_le z x]
      exact ⟨hlt, (hU z hlt).mp (hg.2 hz).1⟩
    have hsub := hg.2.trans inter_subset_left
    have hsub' := hg.2.trans inter_subset_right
    have hres := Measure.restrict_mono hsub (le_refl (volume : Measure (E d)))
    exact hh U u x m t M B b F ho hc hu ⟨ht.1, ht.2.trans hr.2⟩ hM hg.1 (hS _ hx)
      (hell _ hx) (hB.mono hsub') (fun y hy => hD _ hx _ (hsub' hy)) (hb.mono_measure hres)
      (ae_mono hres hm) (hF.mono hsub') (fun y hy => hG _ hx _ (hsub' hy))
      (fun z hz => he z (graph_mono hpatch hz))
  let N := ‖u.snd‖ + M
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) hM
  have hr' := hr.1
  have hbd (p : E d) (hp : ‖p‖ ≤ r) (hpn : ⟪n, p⟫ = 0) : Estimate u p n r M P :=
    hloc p n r ⟨hr.1, le_rfl⟩ ⟨by linarith, hpn.ge⟩ (boundary_region hp hpn hU) (by linarith)
  have hin (x : E d) (hx : ‖x‖ ≤ r / 2) (ht : 0 < ⟪n, x⟫) : Estimate u x 0 ⟪n, x⟫ M P := by
    have hn1 := hn.resolve_left (by intro h; simp [h] at ht)
    have ht' : ⟪n, x⟫ ≤ r := by
      have h := abs_real_inner_le_norm n x
      rw [hn1, one_mul] at h
      linarith [le_abs_self ⟪n, x⟫]
    exact hloc x 0 _ ⟨ht, ht'⟩ ⟨by linarith, ht.le⟩ (interior_region hn1 hx hU) (by linarith)
  choose! g hnorm hnormal herr using hw u M N (le_add_of_nonneg_left (norm_nonneg _))
    (le_add_of_nonneg_right hM) hbd hin
  have hsub : cap n (r / 8) ⊆ cap n (r / 2) := fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (agree (by positivity : 0 < r / 2) herr).mono (fun x h hx => h (hsub hx))
  · intro x hx
    exact ⟨(hnorm x (hsub hx)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN),
      hnormal x (hsub hx)⟩
  · intro x hx y hy
    have hxy : dist x y ≤ r / 2 / 2 := by
      rw [dist_eq_norm]; linarith [hx.1, hy.1, norm_sub_le x y]
    apply (holder herr (hsub hx) (hsub hy) hxy).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hN)
      (Real.sqrt_nonneg _)

section Values

variable {f : ℕ → E d → ℝ} {M : ℝ} {δ : ℕ → ℝ} {g : E d → E d}

private lemma cauchy_values
    (hl : ∀ᶠ i in atTop, ∀ y ∈ U, ∀ z ∈ U, dist (f i y) (f i z) ≤ M * dist y z)
    (ho : IsOpen U) (hv : ∀ᵐ x, Tendsto (fun i => f i x) atTop (𝓝 (u.fst x))) (hx : x ∈ U) :
    Tendsto (fun i => f i x) atTop (𝓝 (limUnder atTop (fun i => f i x))) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hopen : IsOpen {y | M * dist x y < ε / 3} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨y, ⟨hy, hy'⟩, h⟩ := (Measure.dense_of_ae hv).inter_open_nonempty _
    (ho.inter hopen) ⟨x, hx, by simp [hε]⟩
  change M * dist x y < ε / 3 at hy'
  have ht : Tendsto (fun i => f i y) atTop (𝓝 (u.fst y)) := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hl
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp ht.cauchy_map (ε / 3) (by positivity)
  refine ⟨max N K, ?_⟩
  intro i hi j hj
  have h1 := hN i ((le_max_left _ _).trans hi) x hx y hy
  have h2 := hN j ((le_max_left _ _).trans hj) x hx y hy
  have h3 := hK i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  rw [dist_comm (f j x)] at h2
  linarith [dist_triangle (f i x) (f i y) (f j x), dist_triangle (f i y) (f j y) (f j x)]

private lemma converge_gradient (hδ : Tendsto δ atTop (𝓝 0))
    (hgrad : ∀ i x v (M : ℝ), 0 ≤ M → (∀ᵐ y, y ∈ ball x (δ i) → dist (u.snd y) v ≤ M) →
      dist (gradient (f i) x) v ≤ M)
    (hs : IsOpen U) (hc : ContinuousOn g U) (he : ∀ᵐ y, y ∈ U → u.snd y = g y)
    (hx : x ∈ U) : ∃ r > (0 : ℝ), ball x r ⊆ U ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i))
        (fun y => InnerProductSpace.toDual ℝ (E d) (g y)) atTop (ball x r) := by
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hhalf : ball x (R / 2) ⊆ closedBall x R :=
    (ball_subset_ball (half_lt_self hR).le).trans ball_subset_closedBall
  refine ⟨R / 2, half_pos hR, hhalf.trans hsub, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hu'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hc.mono hsub))
    (ε / 2) (half_pos hε)
  filter_upwards [hδ.eventually (gt_mem_nhds (lt_min hη (half_pos hR)))] with i hi y hy
  rw [← toDual_gradient, (InnerProductSpace.toDual ℝ (E d)).isometry.dist_eq, dist_comm]
  refine lt_of_le_of_lt (hgrad i y (g y) (ε / 2) (by positivity) ?_) (half_lt_self hε)
  filter_upwards [he] with z hz hzy
  have h1 := mem_ball.mp hzy
  have h2 : z ∈ closedBall x R := mem_closedBall.mpr (by
    linarith [dist_triangle z y x, mem_ball.mp hy, (lt_min_iff.mp hi).2])
  rw [hz (hsub h2)]
  exact (hu' _ h2 _ (hhalf hy) (h1.trans (lt_min_iff.mp hi).1)).le

private lemma gradient_lipschitz (hδ : Tendsto δ atTop (𝓝 0))
    (hf : ∀ i, Differentiable ℝ (f i))
    (hgrad : ∀ i x v (M : ℝ), 0 ≤ M → (∀ᵐ y, y ∈ ball x (δ i) → dist (u.snd y) v ≤ M) →
      dist (gradient (f i) x) v ≤ M)
    (hr : 0 < r) (hM : 0 ≤ M) (hb : ∀ᵐ y, y ∈ ball x (2 * r) → ‖u.snd y‖ ≤ M) :
    ∀ᶠ i in atTop, ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (f i y) (f i z) ≤ M * dist y z := by
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with i hi y hy z hz
  rw [dist_eq_norm, dist_eq_norm]
  apply (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hf i w) _ hz hy
  intro w hw
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map, ← dist_zero_right]
  apply hgrad i w 0 M hM
  filter_upwards [hb] with p hp hpw
  rw [dist_zero_right]
  exact hp (ball_subset_ball' (show δ i + dist w x ≤ 2 * r by
    linarith [mem_ball.mp hw]) hpw)

/-- A whole-space weak jet has a scalar representative that is `M`-Lipschitz on any ball
where its gradient has norm at most `M ≥ 0` almost everywhere on the concentric double ball.
On any open subset of that ball where a continuous field represents the gradient almost
everywhere, that field is its classical gradient. -/
public theorem value_representative (hu : WeakJet u) :
    ∃ v : E d → ℝ, (⇑u.fst =ᵐ[volume] v) ∧ ∀ x (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ᵐ y, y ∈ ball x (2 * r) → ‖u.snd y‖ ≤ M) →
      (∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (v y) (v z) ≤ M * dist y z) ∧
      ∀ (U : Set (E d)) (g : E d → E d), IsOpen U → U ⊆ ball x r → ContinuousOn g U →
        (∀ᵐ y, y ∈ U → u.snd y = g y) → ∀ y ∈ U, HasGradientAt v (g y) y := by
  obtain ⟨δ, f, _, hδ, hf, hv, hgrad⟩ := hu.smooth_values
  let v := fun x => limUnder atTop (fun i => f i x)
  have hdiff (i : ℕ) := (hf i).differentiable (by simp)
  refine ⟨v, hv.mono (fun _ h => h.limUnder_eq.symm), fun x r M hr hM hb => ?_⟩
  have hl := gradient_lipschitz hδ hdiff hgrad hr hM hb
  have ht (y : E d) (hy : y ∈ ball x r) : Tendsto (fun i => f i y) atTop (𝓝 (v y)) :=
    cauchy_values hl isOpen_ball hv hy
  constructor
  · intro y hy z hz
    exact le_of_tendsto ((ht y hy).dist (ht z hz)) (hl.mono fun _ h => h y hy z hz)
  intro U g ho hsub hc he y hy
  obtain ⟨s, hs, hU, hlim⟩ := converge_gradient hδ hgrad ho hc he hy
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hlim
    (fun i z _ => (hdiff i z).hasFDerivAt) (fun z hz => ht z (hsub (hU hz))) (mem_ball_self hs)

private lemma patch_convex (n : E d) (r : ℝ) : Convex ℝ (patch n r) := by
  have he : patch n r = ball 0 r ∩ {x | n = 0 ∨ 0 < ⟪n, x⟫} := by
    ext; simp [patch]
  rw [he]
  apply (convex_ball _ _).inter
  by_cases hn : n = 0
  · simpa [hn] using (convex_univ (𝕜 := ℝ) (E := E d))
  simp only [hn, false_or]
  exact convex_halfSpace_gt (f := innerSL ℝ n)
    ⟨map_add (innerSL ℝ n), map_smul (innerSL ℝ n)⟩ 0

private lemma patch_closure (n : E d) (r : ℝ) : closure (patch n r) ⊆ cap n r := by
  have hclosed : IsClosed (cap n r) := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ n).continuous)
  refine closure_minimal ?_ hclosed
  exact fun _ h => ⟨h.1.le, h.2.elim (fun he => by simp [he]) (fun he => he.le)⟩

/-- On the closure of a positive-radius patch, within derivatives are unique. -/
public theorem unique_patch (n : E d) (hr : 0 < r) : UniqueDiffOn ℝ (closure (patch n r)) := by
  apply uniqueDiffOn_convex (patch_convex n r).closure
  have hp : 0 < volume.real (patch n r) := Real.sqrt_pos.mp (scale_pos n hr)
  have hn : volume (patch n r) ≠ 0 := by intro h; simp [measureReal_def, h] at hp
  exact (nonempty_of_measure_ne_zero hn).mono
    ((open_patch n r).subset_interior_iff.mpr subset_closure)

/-- On the closure of an open patch, a continuous field agreeing in the interior with the
classical derivative of a continuous function gives its derivative within the closure, by
`hasFDerivWithinAt_closure_of_tendsto_fderiv`. -/
public theorem extend_patch_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : E d → V} {G : E d → E d →L[ℝ] V} (hv : ContinuousOn v (closure (patch n r)))
    (hg : ContinuousOn G (closure (patch n r))) (he : ∀ y ∈ patch n r, HasFDerivAt v (G y) y)
    (hx : x ∈ closure (patch n r)) : HasFDerivWithinAt v (G x) (closure (patch n r)) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv (fun y hy =>
    (he y hy).differentiableAt.differentiableWithinAt) (patch_convex n r) (open_patch n r)
    (fun y hy => (hv y hy).mono subset_closure)
  apply ((hg x hx).mono subset_closure).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy using (he y hy).fderiv.symm

private lemma zero_face {v : E d → ℝ} (hn : n ≠ 0) (hv : ContinuousOn v (ball 0 r))
    (hz : ∀ᵐ x, x ∈ ball (0 : E d) r → ⟪n, x⟫ < 0 → v x = 0)
    (hx : x ∈ ball (0 : E d) r) (he : ⟪n, x⟫ = 0) : v x = 0 := by
  let S := ball (0 : E d) r ∩ {y | ⟪n, y⟫ < 0}
  have ho : IsOpen S := isOpen_ball.inter (isOpen_lt (innerSL ℝ n).continuous continuous_const)
  have h0 : v =ᵐ[volume.restrict S] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem ho.measurableSet] with y hy hy'
    exact hy hy'.1 hy'.2
  have hh := Measure.eqOn_open_of_ae_eq h0 ho (hv.mono inter_subset_left) continuousOn_const
  have ht : Tendsto (fun t : ℝ => x - t • n) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ => x - t • n := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim := ((hv x hx).continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp ht
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds hx)] with t ht' hmem
  refine (hh (show x - t • n ∈ S from ⟨hmem, ?_⟩)).symm
  change ⟪n, x - t • n⟫ < 0
  rw [inner_sub_right, he, real_inner_smul_right, zero_sub]
  exact neg_neg_of_pos (mul_pos ht' (real_inner_self_pos.mpr hn))

/-- A square-root modulus gives continuity by `HolderOnWith.continuousOn` at exponent `1/2`. -/
public lemma continuous_of_modulus {S : Set (E d)} {G : E d → E d} {C : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ C * √(dist x y)) : ContinuousOn G S := by
  apply HolderOnWith.continuousOn (C := C.toNNReal) (r := 1 / 2) _ (by norm_num)
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), dist_eq_norm (G x)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.sqrt_eq_rpow] using
    (h x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.sqrt_nonneg _))

/-- Recover a scalar `C¹` representative up to the flat face from a continuous bounded
representative `g` of the gradient. Assume a zero-trace jet on a domain agreeing with the
prescribed side in the ball of radius `R > 0`, with `‖g‖ ≤ H`, `H ≥ 0`, on the closed cap.
On the half-radius ball the scalar is `H`-Lipschitz and vanishes on the flat face if present.
The within derivative on the closure of the quarter-radius patch is represented by `g`. -/
public theorem value_on_patch {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (hu : u ∈ zeroTrace U)
    (hU : ∀ x, ‖x‖ < R → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫)) (hg : ContinuousOn g (cap n R))
    (hb : ∀ x ∈ cap n R, ‖g x‖ ≤ H) (ha : ∀ᵐ x, x ∈ cap n R → u.snd x = g x) :
    ∃ v : E d → ℝ, (⇑u.fst =ᵐ[volume] v) ∧
      (∀ x ∈ ball 0 (R / 2), ∀ y ∈ ball 0 (R / 2), dist (v x) (v y) ≤ H * dist x y) ∧
      (n ≠ 0 → ∀ x ∈ ball 0 (R / 2), ⟪n, x⟫ = 0 → v x = 0) ∧
      ContDiffOn ℝ 1 v (closure (patch n (R / 4))) ∧
      ∀ x ∈ closure (patch n (R / 4)),
        HasGradientWithinAt v (g x) (closure (patch n (R / 4))) x := by
  obtain ⟨v, hv, hval⟩ := value_representative (show WeakJet u from weak_gradient hu)
  have hbound : ∀ᵐ x, x ∈ ball (0 : E d) (2 * (R / 2)) → ‖u.snd x‖ ≤ H := by
    filter_upwards [ha, zero_outside hu] with x hx hz hx'
    rw [mem_ball_zero_iff, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hx'
    by_cases h : x ∈ U
    · have hc : x ∈ cap n R := ⟨hx'.le, ((hU x hx').mp h).elim
        (fun he => by simp [he]) (fun he => he.le)⟩
      rw [hx hc]; exact hb _ hc
    rw [(hz h).2, norm_zero]; exact hH
  obtain ⟨hl, hd⟩ := hval 0 _ H (half_pos hR) hH hbound
  have hc : ContinuousOn v (ball 0 (R / 2)) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨H, hH⟩) hl).continuousOn
  have hz (hn : n ≠ 0) : ∀ᵐ x, x ∈ ball (0 : E d) (R / 2) → ⟪n, x⟫ < 0 → v x = 0 := by
    filter_upwards [hv, zero_outside hu] with x hx he hx' hneg
    rw [← hx]
    apply (he _).1
    exact fun h => hneg.not_ge (((hU x ((mem_ball_zero_iff.mp hx').trans
      (half_lt_self hR))).mp h).resolve_left hn).le
  let S := patch n (R / 4)
  have hs : closure S ⊆ ball (0 : E d) (R / 2) := by
    intro x hx
    exact mem_ball_zero_iff.mpr ((patch_closure n _ hx).1.trans_lt (by linarith))
  have ht : closure S ⊆ cap n R := by
    intro x hx
    exact ⟨(patch_closure n _ hx).1.trans (by linarith), (patch_closure n _ hx).2⟩
  have ht' : S ⊆ cap n R := subset_closure.trans ht
  have he := hd S g (open_patch _ _) (subset_closure.trans hs) (hg.mono ht')
    (ha.mono fun _ hx h => hx (ht' h))
  let D := fun y => InnerProductSpace.toDual ℝ (E d) (g y)
  have hdc : ContinuousOn D (closure S) :=
    (InnerProductSpace.toDual ℝ (E d)).continuous.comp_continuousOn (hg.mono ht)
  have hde (y) (hy : y ∈ closure S) : HasFDerivWithinAt v (D y) (closure S) y :=
    extend_patch_derivative (hc.mono hs) hdc (fun z h => (he z h).hasFDerivAt) hy
  refine ⟨v, hv, hl, fun hn _ hx => zero_face hn hc (hz hn) hx, ?_, fun y hy => ?_⟩
  · apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (n := 0) (unique_patch n (by positivity : 0 < R / 4))).mpr
    exact ⟨by simp, D, contDiffOn_zero.mpr hdc, hde⟩
  · exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr (hde y hy)

end Values

end MathlibExt.Analysis.PDE.DirichletRegularity.Regularity
