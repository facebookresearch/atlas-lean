/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SmoothCauchyParameter
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Calculus.ContDiffGermExtension
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauges for flat systems of bar derivatives

Solve one coordinate equation at a time. The coefficient of the next equation is holomorphic
in the directions already solved, by commuting the two covariant derivatives on the old gauge.
-/

noncomputable section

namespace LocalBar

open Filter Topology Set Complex
open scoped ContDiff BoundedContinuousFunction

variable {E R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

omit [CompleteSpace R] in
private theorem bar_mul {f g : E → R} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    bar (fun y => f y * g y) v x = bar f v x * g x + f x * bar g v x := by
  let := NormedAlgebra.restrictScalars ℝ ℂ R
  have h := (hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv
  change bar (f * g) v x = _
  simp only [bar, h, add_apply, smul_apply,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_add,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

omit [CompleteSpace R] in
private theorem bar_smooth {f : E → R} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (bar f v) x := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply contDiffAt_const).add
    ((hd.clm_apply contDiffAt_const).const_smul I)).const_smul (1 / 2 : ℂ)

omit [CompleteSpace R] in
private theorem bar_comm {f : E → R} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    bar (bar f v) w x = bar (bar f w) v x := by
  have h (u : E) := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp) |>.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)
  have hd (u : E) := ((h u).add ((h (I • u)).const_smul I)).const_smul (1 / 2 : ℂ)
  have he (u t : E) : fderiv ℝ (bar f u) x t = (1 / 2 : ℂ) •
      (fderiv ℝ (fderiv ℝ f) x t u + I • fderiv ℝ (fderiv ℝ f) x t (I • u)) := by
    unfold bar
    erw [(hd u).fderiv]
    simp
  have hs := hf.isSymmSndFDerivAt (by simp)
  unfold bar at *
  simp only [he, hs.eq w v, hs.eq w (I • v), hs.eq (I • w) v, hs.eq (I • w) (I • v)]
  module

variable [FiniteDimensional ℂ E]

omit [CompleteSpace R] [FiniteDimensional ℂ E] in
private theorem bar_add {f g : E → R} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    bar (fun y => f y + g y) v x = bar f v x + bar g v x := by
  simp only [bar, fderiv_fun_add hf hg, add_apply, smul_add]
  abel

omit [CompleteSpace R] [FiniteDimensional ℂ E] in
private theorem bar_congr {f g : E → R} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    bar f v x = bar g v x := by
  rw [bar, bar, h.fderiv_eq]

omit [FiniteDimensional ℂ E] in
private theorem smooth_inverse {Q : E → R} {x : E} (hQ : ContDiffAt ℝ ∞ Q x)
    (hu : IsUnit (Q x)) : ContDiffAt ℝ ∞ (fun y => Ring.inverse (Q y)) x := by
  have h : ContDiffAt ℂ ∞ Ring.inverse (Q x) := contDiffAt_ringInverse ℂ hu.unit
  exact (h.restrict_scalars ℝ).comp x hQ

omit [FiniteDimensional ℂ E] in
private theorem bar_post {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : E → V} {g : V → W} {x : E}
    (hg : DifferentiableAt ℂ g (f x)) (hf : DifferentiableAt ℝ f x) (v : E) :
    bar (fun y => g (f y)) v x = fderiv ℂ g (f x) (bar f v x) := by
  have hd := (hg.hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  change bar (g ∘ f) v x = _
  rw [bar, hd.fderiv, bar, map_smul (fderiv ℂ g (f x)), map_add (fderiv ℂ g (f x)),
    map_smul (fderiv ℂ g (f x))]
  rfl

omit [FiniteDimensional ℂ E] [CompleteSpace R] in
private theorem bar_line {f : E → R} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    bar (fun z : ℂ => f (x + z • v)) 1 0 = bar f v x := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  have hd := (L.restrictScalars ℝ).hasFDerivAt (x := (0 : ℂ)) |>.const_add x
  have he : DifferentiableAt ℝ f (x + L 0) := by simpa using hf
  have h := he.hasFDerivAt.comp 0 hd
  change bar (f ∘ fun z => x + (L.restrictScalars ℝ) z) 1 0 = _
  rw [bar, h.fderiv]
  simp [bar, L]

omit [FiniteDimensional ℂ E] [CompleteSpace R] in
private theorem bar_scale {f : E → R} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) (c : ℝ) :
    bar (fun y => c • f y) v x = c • bar f v x := by
  simp only [bar, fderiv_fun_const_smul hf, smul_apply, smul_comm I c,
    ← smul_add, smul_comm (1 / 2 : ℂ) c]

omit [FiniteDimensional ℂ E] [CompleteSpace R] in
private theorem old_direction (b : E → ℂ →ᵇ R) {y w : E} (hb : DifferentiableAt ℝ b y)
    (hv : DifferentiableAt ℂ value (b y))
    (h : ∀ z, bar (fun u => b u z) w y = 0) : bar (fun u => value (b u)) w y = 0 := by
  rw [bar_post hv hb]
  have he : bar b w y = 0 := by
    ext z
    let L := BoundedContinuousFunction.evalCLM (β := R) ℂ z
    change L (bar b w y) = 0
    simpa only [L.fderiv] using (bar_post (g := ⇑L) L.differentiableAt hb w).symm.trans (h z)
  rw [he, map_zero]

omit [FiniteDimensional ℂ E] in
private theorem one_direction (x v : E) (l : E →L[ℂ] ℂ) (hl : l v = 1)
    (s : Set E) (hs : ∀ w ∈ s, l w = 0) (f : E → R) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ᶠ y in 𝓝 x, ∀ w ∈ s, bar f w y = 0) :
    ∃ q : E → R, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y ∧ IsUnit (q y) ∧
      bar q v y + f y * q y = 0 ∧ ∀ w ∈ s, bar q w y = 0 := by
  let := NormedAlgebra.restrictScalars ℝ ℂ R
  obtain ⟨δ, hδ, hspec⟩ := Metric.eventually_nhds_iff_ball.mp (value_spec (R := R))
  have hn : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
    hf.continuous.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨ρ, hρ, hloc⟩ := Metric.eventually_nhds_iff_ball.mp (ho.and hn)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ 2 * ‖ε • v‖ < ρ / 2 ∧ ε * (‖f x‖ + 1) < δ := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * ‖ε • v‖ < ρ / 2 :=
      (show ContinuousAt (fun ε : ℝ => 2 * ‖ε • v‖) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos hρ)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ε * (‖f x‖ + 1) < δ :=
      (show ContinuousAt (fun ε : ℝ => ε * (‖f x‖ + 1)) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using hδ)
    exact (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((h1.and h2).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε, hεv, hεf⟩ := hsmall.exists
  let u := ε • v
  let t := fun y => l (y - x) / (ε : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let F := fun y z => (ε * χ (z + t y)) • f (y + z • u)
  have ht : ContDiff ℝ ∞ t :=
    (((l.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)).div_const _)
  have hF : ContDiff ℝ ∞ (fun p : E × ℂ => F p.1 p.2) := by
    unfold F
    exact (contDiff_const.mul (χ.contDiff.comp (contDiff_snd.add (ht.comp contDiff_fst)))).smul
      (hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const)))
  have hzero (y : E) (z : ℂ) (hz : 1 + ‖t y‖ ≤ ‖z‖) : F y z = 0 := by
    have h' := norm_sub_norm_le z (-t y)
    rw [norm_neg, sub_neg_eq_add] at h'
    have hc : χ (z + t y) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]; change 1 ≤ _; linarith)
    simp [F, hc]
  have hc (y : E) : Continuous (F y) := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hb (y : E) : ∃ C, ∀ z, ‖F y z‖ ≤ C := by
    have hk : HasCompactSupport (F y) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) (1 + ‖t y‖))
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_ge fun h => hz (hzero _ _ h)
    exact hk.exists_bound_of_continuous (hc y)
  let b := fun y => BoundedContinuousFunction.ofNormedAddCommGroup (F y) (hc y) _
    (hb y).choose_spec
  have hB : ContDiff ℝ ∞ b := by
    refine smooth_family b hF fun y => ⟨1 + (‖t y‖ + 1), ?_⟩
    filter_upwards [ht.continuous.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖t y‖ < ‖t y‖ + 1 from lt_add_one _)] with a ha z hz
    exact hzero a z (by linarith)
  let q := fun y => value (b y)
  refine ⟨q, ?_⟩
  have ht0 : t x = 0 := by simp [t]
  have ht1 : ∀ᶠ y in 𝓝 x, ‖t y‖ < 1 / 2 := ht.continuous.norm.continuousAt.eventually_lt
    continuousAt_const (by rw [ht0, norm_zero]; norm_num)
  filter_upwards [ht1, Metric.ball_mem_nhds x (half_pos hρ)] with y hy hyx
  have hclose (z : ℂ) (hz : ‖z‖ ≤ 2) : y + z • u ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, dist_eq_norm] at hyx ⊢
    rw [add_sub_right_comm]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul]
    exact (add_lt_add_of_lt_of_le hyx (mul_le_mul_of_nonneg_right hz (norm_nonneg u))).trans
      (by change ρ / 2 + 2 * ‖ε • v‖ < ρ; linarith)
  have hfar (z : ℂ) (hz : 2 < ‖z‖) : b y z = 0 := hzero y z (by linarith)
  have hsmall' : b y ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt (BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_) hεf
    intro z
    by_cases hz : ‖z‖ ≤ 2
    · change ‖(ε * χ (z + t y)) • f (y + z • u)‖ ≤ _
      rw [norm_smul_of_nonneg (mul_nonneg hε.le χ.nonneg)]
      exact mul_le_mul (mul_le_of_le_one_right hε.le χ.le_one)
        (hloc _ (hclose z hz)).2.le (norm_nonneg _) hε.le
    · rw [hfar z (lt_of_not_ge hz), norm_zero]
      positivity
  obtain ⟨hv, hu, he⟩ := hspec _ hsmall'
  have hq : ContDiffAt ℝ ∞ q y := ContDiffAt.comp (g := value (R := R)) (f := b) y
    (hv.restrict_scalars ℝ) hB.contDiffAt
  refine ⟨hq, hu, ?_, ?_⟩
  · have hsmooth : ContDiff ℝ ∞ (⇑(b y)) := hF.comp (contDiff_const.prodMk contDiff_id)
    have hshift : (fun a => value (shift a (b y))) = fun a : ℂ => q (y + a • u) := by
      funext a
      apply congrArg value
      ext z
      change F y (z + a) = F (y + a • u) z
      have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
      have ht' : t (y + a • u) = t y + a := by
        unfold t u
        rw [add_sub_right_comm, ← Complex.coe_smul, map_add, map_smul, map_smul, hl,
          smul_eq_mul, smul_eq_mul, mul_one, add_div, mul_div_cancel_right₀ _ hε']
      simp only [F, ht', add_smul]
      rw [add_assoc z, add_comm a (t y), add_assoc y, add_comm (z • u)]
    have hc0 : χ (0 + t y) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, zero_add]; exact hy.le)
    have hb0 : b y 0 = ε • f y := by
      change F y 0 = _
      simp only [F, hc0, zero_smul, add_zero, mul_one]
    have h := he hsmooth hfar
    rw [hshift, bar_line (hq.differentiableAt (by simp)), hb0, smul_mul_assoc] at h
    apply (smul_eq_zero_iff_right hε.ne').mp
    rw [smul_add]
    have hscale : bar q u y = ε • bar q v y := by
      simp only [bar, u, smul_comm I ε, map_smul, ← smul_add, smul_comm (1 / 2 : ℂ) ε]
    rw [hscale] at h
    exact h
  · intro w hw
    refine old_direction b (hB.differentiable (by simp) _) (hv.differentiableAt (by simp)) ?_
    intro z
    have hz' : DifferentiableAt ℝ (fun a => b a z) y :=
      ((BoundedContinuousFunction.evalCLM (β := R) ℝ z).differentiableAt.comp y
        (hB.differentiable (by simp) y))
    rw [← bar_line hz' w]
    have ht' (a : ℂ) : t (y + a • w) = t y := by
      simp [t, hs w hw]
    have hline : (fun a : ℂ => b (y + a • w) z) =
        fun a : ℂ => (ε * χ (z + t y)) • f (y + z • u + a • w) := by
      funext a
      change F (y + a • w) z = _
      unfold F
      rw [ht', add_right_comm y]
    have hd : DifferentiableAt ℝ (fun a : ℂ => f (y + z • u + a • w)) 0 :=
      (hf.differentiable (by simp)).differentiableAt.comp 0
        (show DifferentiableAt ℝ (fun a : ℂ => y + z • u + a • w) 0 by fun_prop)
    rw [hline, bar_scale hd, bar_line (hf.differentiable (by simp) _)]
    by_cases hz : ‖z‖ ≤ 2
    · rw [(hloc _ (hclose z hz)).1 w hw, smul_zero]
    · have h' := norm_sub_norm_le z (-t y)
      rw [norm_neg, sub_neg_eq_add] at h'
      have hχ : χ (z + t y) = 0 := χ.zero_of_le_dist (by
        rw [dist_zero_right]; change 1 ≤ _; linarith)
      rw [hχ, mul_zero, zero_smul]

variable {n : ℕ}

omit [FiniteDimensional ℂ E] in
private theorem next_coeff (x v w : E) (B C Q : E → R)
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ B y ∧ ContDiffAt ℝ ∞ C y ∧
      ContDiffAt ℝ ∞ Q y ∧ IsUnit (Q y) ∧ bar Q w y + B y * Q y = 0)
    (hf : bar C w x - bar B v x + B x * C x - C x * B x = 0) :
    bar (fun y => Ring.inverse (Q y) * (bar Q v y + C y * Q y)) w x = 0 := by
  let := NormedAlgebra.restrictScalars ℝ ℂ R
  obtain ⟨hb, hc, hq, hu, hw⟩ := h.self_of_nhds
  let D := fun y => Ring.inverse (Q y) * (bar Q v y + C y * Q y)
  have hd : ContDiffAt ℝ ∞ D x := (smooth_inverse hq hu).mul
    ((bar_smooth hq v).add (hc.mul hq))
  have h1 : (fun y => Q y * D y) =ᶠ[𝓝 x] (fun y => bar Q v y + C y * Q y) :=
    h.mono fun y hy => Ring.mul_inverse_cancel_left _ _ hy.2.2.2.1
  have h2 : (fun y => bar Q w y + B y * Q y) =ᶠ[𝓝 x] (fun _ => 0) :=
    h.mono fun y hy => hy.2.2.2.2
  have h3 := bar_congr h1 w
  have h4 := bar_congr h2 v
  have dq := hq.differentiableAt (by simp)
  rw [bar_mul dq (hd.differentiableAt (by simp)),
    bar_add ((bar_smooth hq v).differentiableAt (by simp)) ((hc.mul hq).differentiableAt (by simp)),
    bar_mul (hc.differentiableAt (by simp)) dq, bar_comm hq v w] at h3
  rw [bar_add ((bar_smooth hq w).differentiableAt (by simp))
      ((hb.mul hq).differentiableAt (by simp)), bar_mul (hb.differentiableAt (by simp)) dq] at h4
  have hzero : bar (fun _ : E => (0 : R)) v x = 0 := by simp [bar]
  rw [hzero] at h4
  change bar D w x = 0
  apply hu.mul_right_eq_zero.mp
  rw [eq_sub_of_add_eq' h3, eq_neg_of_add_eq_zero_left h4, eq_neg_of_add_eq_zero_left hw,
    neg_mul, mul_assoc (B x), show Q x * D x = _ from h1.self_of_nhds]
  calc
    _ = (bar C w x - bar B v x + B x * C x - C x * B x) * Q x := by noncomm_ring
    _ = 0 := by rw [hf, zero_mul]

private theorem partial_gauge (x : E) (e : Module.Basis (Fin n) ℂ E) (B : E → E → R)
    (h : ∀ᶠ y in 𝓝 x, (∀ v, ContDiffAt ℝ ∞ (B v) y) ∧ ∀ v w,
      bar (B w) v y - bar (B v) w y + B v y * B w y - B w y * B v y = 0)
    (s : Finset (Fin n)) : ∃ Q : E → R, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ Q y ∧ IsUnit (Q y) ∧ ∀ j ∈ s, bar Q (e j) y + B (e j) y * Q y = 0 := by
  let := NormedAlgebra.restrictScalars ℝ ℂ R
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, .of_forall fun _ => ⟨contDiffAt_const, isUnit_one, by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨Q, hQ⟩ := ih
    let D := fun y => Ring.inverse (Q y) * (bar Q (e i) y + B (e i) y * Q y)
    have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ D y := by
      filter_upwards [hQ, h] with y hy hb
      exact (smooth_inverse hy.1 hy.2.1).mul
        ((bar_smooth hy.1 _).add ((hb.1 _).mul hy.1))
    let := FiniteDimensional.trans ℝ ℂ E
    obtain ⟨W, hW, hWopen, hx⟩ := mem_nhds_iff.mp hd
    have hD : ContDiffOn ℝ ∞ D W := fun _ hy => (hW hy).contDiffWithinAt
    obtain ⟨f, hf, he⟩ := hD.exists_contDiff_eventuallyEq hWopen hx
    let l := (e.coord i).toContinuousLinearMap
    have hl : l (e i) = 1 := by simp [l, Module.Basis.coord_apply]
    have hs : ∀ w ∈ e '' (s : Set (Fin n)), l w = 0 := by
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [l, Module.Basis.coord_apply, hji]
    have ho : ∀ᶠ y in 𝓝 x, ∀ w ∈ e '' (s : Set (Fin n)), bar f w y = 0 := by
      filter_upwards [he.eventually_nhds, h.eventually_nhds, hQ.eventually_nhds] with y hy hb hq
      rintro _ ⟨j, hj, rfl⟩
      rw [bar_congr hy]
      refine next_coeff y (e i) (e j) (B (e j)) (B (e i)) Q ?_ (hb.self_of_nhds.2 _ _)
      filter_upwards [hb, hq] with z hz hz'
      exact ⟨hz.1 _, hz.1 _, hz'.1, hz'.2.1, hz'.2.2 _ hj⟩
    obtain ⟨q, hq⟩ := one_direction x (e i) l hl _ hs f hf ho
    refine ⟨fun y => Q y * q y, ?_⟩
    filter_upwards [hQ, hq, he] with y h1 h2 he'
    refine ⟨h1.1.mul h2.1, h1.2.1.mul h2.2.1, fun j hj => ?_⟩
    rw [bar_mul (h1.1.differentiableAt (by simp)) (h2.1.differentiableAt (by simp)),
      ← mul_assoc (B (e j) y), add_right_comm, ← add_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [eq_neg_of_add_eq_zero_left h2.2.2.1, he', mul_neg, ← mul_assoc (Q y)]
      unfold D
      rw [Ring.mul_inverse_cancel_left _ _ h1.2.1, add_neg_cancel]
    · rw [h1.2.2 _ hj, h2.2.2.2 _ ⟨j, hj, rfl⟩, zero_mul, mul_zero, zero_add]

/-- Let `A` be a real-linear one-form on a finite-dimensional complex normed space with a
chosen complex basis, valued in a complex Banach algebra. If its antiholomorphic part `B`
is real smooth in the base point for every direction and has zero bar curvature near `x`,
there is a smooth invertible local solution of `bar Q + B Q = 0` with `Q x = 1`. -/
public theorem local_gauge (x : E) (e : Module.Basis (Fin n) ℂ E) (A : E → E →L[ℝ] R)
    (B : E → E → R) (hB : ∀ v y, B v y = (1 / 2 : ℂ) • (A y v + I • A y (I • v)))
    (h : ∀ᶠ y in 𝓝 x, (∀ v, ContDiffAt ℝ ∞ (B v) y) ∧ ∀ v w,
      bar (B w) v y - bar (B v) w y + B v y * B w y - B w y * B v y = 0) :
    ∃ Q : E → R, Q x = 1 ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Q y ∧ IsUnit (Q y) ∧
      ∀ v, bar Q v y + B v y * Q y = 0 := by
  let := NormedAlgebra.restrictScalars ℝ ℂ R
  obtain ⟨Q, hQ⟩ := partial_gauge x e B h Finset.univ
  let P := Ring.inverse (Q x)
  have hu := hQ.self_of_nhds.2.1
  have hP : IsUnit P := by
    rw [show P = ↑(hu.unit⁻¹) from Ring.inverse_unit hu.unit]
    exact Units.isUnit _
  refine ⟨fun y => Q y * P, Ring.mul_inverse_cancel _ hu, ?_⟩
  filter_upwards [hQ] with y hy
  refine ⟨hy.1.mul contDiffAt_const, hy.2.1.mul hP, fun v => ?_⟩
  let L : E →ₗ[ℝ] R :=
    { toFun := fun u => bar Q u y + B u y * Q y
      map_add' := by
        intros
        simp only [hB, bar, smul_add, map_add, add_mul]
        abel
      map_smul' := by
        intro c u
        simp only [hB, bar, RingHom.id_apply, smul_comm I c, map_smul, ← smul_add,
          smul_comm (1 / 2 : ℂ) c, smul_mul_assoc] }
  have hI (u : E) : L (I • u) = -(I • L u) := by
    change bar Q (I • u) y + B (I • u) y * Q y = -(I • (bar Q u y + B u y * Q y))
    simp only [hB, bar, smul_smul I I, I_mul_I, neg_smul, one_smul, map_neg,
      add_mul, smul_mul_assoc, neg_mul, smul_add, smul_neg, smul_comm I (1 / 2 : ℂ)]
    abel
  have hv : L v = 0 := by
    rw [← e.sum_repr v, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hz : L (e j) = 0 := hy.2.2 j hj
    generalize e.repr v j = a
    rw [← Complex.re_add_im a, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
      map_add, map_smul, map_smul, hI, hz]
    simp
  rw [bar_mul (hy.1.differentiableAt (by simp)) (differentiableAt_const _),
    show bar (fun _ : E => P) v y = 0 by simp [bar], mul_zero, add_zero, ← mul_assoc,
    ← add_mul]
  exact congrArg (fun a => a * P) hv |>.trans (zero_mul _)

end LocalBar
