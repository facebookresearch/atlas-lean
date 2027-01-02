/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Inversion
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import MathlibExt.Analysis.Complex.LogNormHarmonicPlane
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving planes for the inverted equation

A positive maximum of the reflection difference divided by a barrier must stay away from
infinity, the reflected pole and the plane. The barrier adds an inverse square root of the
distance to the pole to a bounded exponential correction in the normal direction. Both
terms have nonpositive Laplacian on the half-space. We clear denominators before taking
a limit, so that the estimates themselves exclude contact at the singularity.
-/

noncomputable section

open Filter Topology Metric Set Laplacian InnerProductSpace EuclideanGeometry
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
open MathlibExt.Analysis.Complex.LogNormHarmonicPlaneWanted (laplacian_comp_linearIsometryEquiv)
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {p M l K : ℝ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
variable {e x : EuclideanSpace ℝ (Fin N)}
local notation "X" => EuclideanSpace ℝ (Fin N)

private def mirror (e : X) (l : ℝ) (x : X) : X :=
  (ℝ ∙ e)ᗮ.reflection x + (2 * l) • e

private def correction (e : X) (l K : ℝ) (x : X) : ℝ :=
  Real.exp (K * (⟪e, x⟫ - l))

private def weight (e : X) (l K : ℝ) (x : X) : ℝ :=
  ‖mirror e l x‖ ^ (-(1 / 2 : ℝ)) + (1 - correction e l K x)

private structure Inverted (p M : ℝ) (v : X → ℝ) : Prop where
  dim : 3 ≤ N
  power : 1 < p
  sub : p * (N - 2 : ℝ) < N + 2
  bound : 0 < M
  reg : ∀ x ≠ 0, ContDiffAt ℝ 2 v x
  pos : ∀ x ≠ 0, 0 < v x
  decay : ∀ x ≠ 0, v x ≤ M * ‖x‖ ^ (2 - N : ℝ)
  eqn : ∀ x ≠ 0, -Δ v x = ‖x‖ ^ (p * (N - 2 : ℝ) - N - 2) * v x ^ p

private def bad (v : X → ℝ) (e : X) (l : ℝ) : Prop :=
  ∃ x, ⟪e, x⟫ < l ∧ mirror e l x ≠ 0 ∧ v (mirror e l x) < v x

private lemma mirror_apply (he : ‖e‖ = 1) (l : ℝ) (x : X) :
    mirror e l x = x + (2 * (l - ⟪e, x⟫)) • e := by
  unfold mirror
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he]
  simp only [RCLike.ofReal_one, one_pow, div_one]
  module

private lemma mirror_lt (he : ‖e‖ = 1) (hl : l < 0) (hx : ⟪e, x⟫ < l) :
    ‖mirror e l x‖ < ‖x‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mirror_apply he, norm_add_sq_real, real_inner_smul_right, real_inner_comm e,
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_neg_of_neg_of_pos hl (sub_pos.mpr hx)]

private lemma normal_le (he : ‖e‖ = 1) (hx : ⟪e, x⟫ ≤ l) : -l ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm e x
  rw [he, one_mul, abs_le] at h
  linarith

private lemma mirror_cont (e : X) : Continuous (fun a : ℝ × X => mirror e a.1 a.2) := by
  unfold mirror
  fun_prop

private lemma mirror_smooth (e : X) (l : ℝ) : ContDiff ℝ 2 (mirror e l) := by
  unfold mirror
  fun_prop

private lemma mirror_laplacian (v : X → ℝ) (e : X) (l : ℝ) (x : X) :
    Δ (v ∘ mirror e l) x = Δ v (mirror e l x) := by
  let f : X → ℝ := fun y => v (y + (2 * l) • e)
  let R := (ℝ ∙ e)ᗮ.reflection
  change Δ (f ∘ R) x = Δ v (R x + (2 * l) • e)
  rw [laplacian_comp_linearIsometryEquiv]
  simp only [Function.comp_apply, f, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_right]

private lemma correction_laplacian (he : ‖e‖ = 1) (l K : ℝ) (x : X) :
    Δ (correction e l K) x = K ^ 2 * correction e l K x := by
  have h : ContDiff ℝ 2 (correction e l K) :=
    (contDiff_const.mul ((innerSL ℝ e).contDiff.sub contDiff_const)).exp
  have hd (y : X) : iteratedFDeriv ℝ 2 (correction e l K) x ![y, y] =
      K ^ 2 * correction e l K x * ⟪e, y⟫ ^ 2 := by
    rw [iteratedFDeriv_two_apply_eq_deriv_deriv h.contDiffAt]
    let f := fun t : ℝ => correction e l K (x + t • y)
    have hf (t : ℝ) : HasDerivAt f (f t * (K * ⟪e, y⟫)) t := by
      unfold f correction
      simp only [inner_add_right, real_inner_smul_right]
      simpa using (((((hasDerivAt_id' t).mul_const ⟪e, y⟫).const_add ⟪e, x⟫).sub_const l).const_mul
        K).exp
    change deriv (deriv f) 0 = _
    rw [show deriv f = fun t => f t * (K * ⟪e, y⟫) from funext fun t => (hf t).deriv,
      ((hf 0).mul_const _).deriv]
    simp only [f, zero_smul, add_zero]
    ring
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp_rw [hd, ← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left, he, one_pow, mul_one]

private lemma weight_bounds (hK : 0 < K) (hx : ⟪e, x⟫ ≤ l) :
    1 / Real.sqrt ‖mirror e l x‖ ≤ weight e l K x ∧
      weight e l K x ≤ 1 / Real.sqrt ‖mirror e l x‖ + 1 := by
  have hc : correction e l K x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hx))
  have hpos : 0 < correction e l K x := Real.exp_pos _
  unfold weight
  rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, one_div]
  exact ⟨le_add_of_nonneg_right (sub_nonneg.mpr hc), add_le_add le_rfl (by linarith)⟩

private lemma weight_laplacian (hN : 3 ≤ N) (he : ‖e‖ = 1) (hn : mirror e l x ≠ 0) (K : ℝ) :
    ContDiffAt ℝ 2 (weight e l K) x ∧
      1 / (4 * ‖mirror e l x‖ ^ 2 * Real.sqrt ‖mirror e l x‖) + K ^ 2 * correction e l K x ≤
        -Δ (weight e l K) x := by
  let f : X → ℝ := fun y => ‖y‖ ^ (-(1/2 : ℝ))
  let a := f ∘ mirror e l
  let b := (fun _ : X => (1 : ℝ)) - correction e l K
  have h₁ : ContDiffAt ℝ 2 f (mirror e l x) :=
    (contDiffAt_id.norm ℝ hn).rpow_const_of_ne (norm_ne_zero_iff.mpr hn)
  have ha : ContDiffAt ℝ 2 a x := h₁.comp x (mirror_smooth _ _).contDiffAt
  have he' : ContDiffAt ℝ 2 (correction e l K) x := by
    unfold correction
    exact (contDiffAt_const.mul ((innerSL ℝ e).contDiff.contDiffAt.sub contDiffAt_const)).exp
  have hb : ContDiffAt ℝ 2 b x := contDiffAt_const.sub he'
  refine ⟨ha.add hb, ?_⟩
  have hconst : ContDiffAt ℝ 2 (fun _ : X => (1 : ℝ)) x := contDiffAt_const
  change _ ≤ -Δ (a + b) x
  rw [ha.laplacian_add hb, show Δ a x = Δ f (mirror e l x) from mirror_laplacian _ _ _ _,
    show Δ b x = _ from hconst.laplacian_sub he', laplacian_const, Pi.zero_apply,
    correction_laplacian he, show Δ f (mirror e l x) = _ from laplacian_power _ hn]
  let d := ‖mirror e l x‖
  have hd : 0 < d := norm_pos_iff.mpr hn
  have hpow : d ^ (-(1/2 : ℝ) - 2) = 1 / (d ^ 2 * Real.sqrt d) := by
    rw [Real.rpow_sub hd, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, Real.rpow_two]
    field_simp
  rw [hpow, show 1 / (4 * d ^ 2 * Real.sqrt d) = 1 / 4 * (1 / (d ^ 2 * Real.sqrt d)) by
    field_simp]
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith only [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ 1 / (d ^ 2 * Real.sqrt d))]

private lemma power_slope {a b : ℝ} (hp : 1 < p) (hb : 0 < b) (h : b ≤ a) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hf := Real.differentiable_rpow_const hp.le
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope _ h hf.continuous.continuousOn hf.differentiableOn
  rw [Real.deriv_rpow_const] at he
  rw [← div_le_iff₀ (sub_pos.mpr h), ← he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb.trans hc.1).le hc.2.le
    (sub_nonneg.mpr hp.le)) (by linarith)

private lemma Inverted.strict (hv : Inverted p M v) (he : ‖e‖ = 1) (hl : l < 0)
    (hx : ⟪e, x⟫ < l) (hn : mirror e l x ≠ 0) (h : v (mirror e l x) ≤ v x) :
    -Δ (v - v ∘ mirror e l) x < p * M ^ (p - 1) / ‖x‖ ^ 4 * (v x - v (mirror e l x)) := by
  let y := mirror e l x
  let b := p * (N - 2 : ℝ) - N - 2
  have hb : b < 0 := by unfold b; linarith [hv.sub]
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hn
  have hxy : ‖y‖ < ‖x‖ := mirror_lt he hl hx
  have hr := hy.trans hxy
  have hx0 := norm_pos_iff.mp hr
  have hp := hv.power
  have hd : ContDiffAt ℝ 2 (v ∘ mirror e l) x := (hv.reg _ hn).comp x
    (mirror_smooth _ _).contDiffAt
  have eq : -Δ (v - v ∘ mirror e l) x = ‖x‖ ^ b * v x ^ p - ‖y‖ ^ b * v y ^ p := by
    rw [(hv.reg _ hx0).laplacian_sub hd, mirror_laplacian,
      show ∀ a b : ℝ, -(a - b) = -a - -b by intros; ring, hv.eqn _ hx0, hv.eqn _ hn]
  have hbound : ‖x‖ ^ b * (p * v x ^ (p - 1)) ≤ p * M ^ (p - 1) / ‖x‖ ^ 4 := by
    calc
      _ ≤ ‖x‖ ^ b * (p * (M * ‖x‖ ^ (2 - N : ℝ)) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hv.pos _ hx0).le (hv.decay _ hx0) (by linarith))
          (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hv.bound.le (by positivity), ← Real.rpow_mul hr.le]
        have hr4 : ‖x‖ ^ b * ‖x‖ ^ ((2 - N : ℝ) * (p - 1)) = (‖x‖ ^ 4)⁻¹ := by
          rw [← Real.rpow_add hr, show b + (2 - N : ℝ) * (p - 1) = -(4 : ℝ) by unfold b; ring,
            Real.rpow_neg hr.le]
          norm_num
        rw [div_eq_mul_inv, ← hr4]
        ring
  rw [eq]
  calc
    _ < ‖x‖ ^ b * (v x ^ p - v y ^ p) := by
      rw [mul_sub]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hy hxy hb)
        (Real.rpow_pos_of_pos (hv.pos _ hn) _)) _
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left (power_slope hp (hv.pos _ hn) h)
        (Real.rpow_nonneg hr.le b)
      rw [← mul_assoc] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h))

private lemma Inverted.maximum (hv : Inverted p M v) (he : ‖e‖ = 1) (hl : l < 0)
    (hK : 0 < K) (hb : bad v e l) :
    ∃ (x : X) (c : ℝ), ⟪e, x⟫ < l ∧ mirror e l x ≠ 0 ∧ 0 < c ∧
      v x - v (mirror e l x) = c * weight e l K x ∧
      IsLocalMax ((v - v ∘ mirror e l) - c • weight e l K) x := by
  obtain ⟨z, hz, hz0, hbad⟩ := hb
  let d := fun y => ‖mirror e l y‖
  let g := weight e l K
  let w := v - v ∘ mirror e l
  let F : X → ℝ := fun y => w y / g y
  let A : X → ℝ := fun y => M * ‖y‖ ^ (2 - N : ℝ) * Real.sqrt (d y)
  have hM := hv.bound
  have hn (y : X) (hy : ⟪e, y⟫ ≤ l) : 0 < ‖y‖ := (neg_pos.mpr hl).trans_le (normal_le he hy)
  have hg (y : X) (hy : ⟪e, y⟫ ≤ l) (hr : mirror e l y ≠ 0) : 0 < g y :=
    (one_div_pos.mpr (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hr))).trans_le
      (weight_bounds hK hy).1
  have hub (y : X) (hy : ⟪e, y⟫ ≤ l) (hr : mirror e l y ≠ 0) : F y ≤ A y := by
    have hs : 0 < Real.sqrt (d y) := Real.sqrt_pos_of_pos (norm_pos_iff.mpr hr)
    have hp : 0 < M * ‖y‖ ^ (2 - N : ℝ) := mul_pos hM (Real.rpow_pos_of_pos (hn y hy) _)
    apply (div_le_iff₀ (hg y hy hr)).mpr
    calc
      w y ≤ M * ‖y‖ ^ (2 - N : ℝ) :=
        (sub_le_self _ (hv.pos _ hr).le).trans (hv.decay _ (norm_pos_iff.mp (hn y hy)))
      _ = A y * (1 / Real.sqrt (d y)) := by unfold A; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_bounds hK hy).1 (mul_nonneg hp.le hs.le)
  have hFz : 0 < F z := div_pos (sub_pos.mpr hbad) (hg z hz.le hz0)
  have hAz := hFz.trans_le (hub z hz.le hz0)
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hv.dim
  have ht : Tendsto (fun r : ℝ => M * r ^ ((2 - N : ℝ) + 1 / 2)) atTop (𝓝 0) := by
    simpa only [neg_neg, mul_zero] using (tendsto_const_nhds (x := M)).mul
      (tendsto_rpow_neg_atTop (by linarith : 0 < -((2 - N : ℝ) + 1 / 2)))
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop ‖z‖).and
    (ht.eventually_lt_const (half_pos hFz))).exists
  let B := closedBall (0 : X) R ∩ {y : X | ⟪e, y⟫ ≤ l}
  let S := {y | y ∈ B ∧ F z / 2 ≤ A y}
  have hB : IsCompact B := (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have hAc (y : X) (hy : ⟪e, y⟫ ≤ l) : ContinuousAt A y := by
    have hy0 := (hn y hy).ne'
    unfold A d
    exact (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
      (Or.inl hy0))).mul (mirror_smooth e l).continuous.norm.sqrt.continuousAt
  have hS : IsCompact S := hB.of_isClosed_subset (hB.isClosed.isClosed_le continuousOn_const
    (fun y hy => (hAc y hy.2).continuousWithinAt)) (fun _ h => h.1)
  have hsz : z ∈ S := ⟨⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hR.le), hz.le⟩,
    (half_le_self hFz.le).trans (hub z hz.le hz0)⟩
  have hsn (y) (hy : y ∈ S) : mirror e l y ≠ 0 := by
    intro heq
    have h := (half_pos hFz).trans_le hy.2
    simp [A, d, heq] at h
  have hFc : ContinuousOn F S := by
    intro y hy
    have hy0 := norm_pos_iff.mp (hn _ hy.1.2)
    have hc := ((hv.reg _ hy0).sub ((hv.reg _ (hsn _ hy)).comp y
      (mirror_smooth _ _).contDiffAt)).continuousAt
    have hw : ContinuousAt g y := (weight_laplacian hv.dim he (hsn _ hy) K).1.continuousAt
    exact (hc.div hw (hg _ hy.1.2 (hsn _ hy)).ne').continuousWithinAt
  obtain ⟨x, hx, hm⟩ := hS.exists_isMaxOn ⟨z, hsz⟩ hFc
  have hxf : F z ≤ F x := hm hsz
  have hpos := hFz.trans_le hxf
  have hnx := hsn x hx
  have hxl : ⟪e, x⟫ ≤ l := hx.1.2
  have hgx := hg x hxl hnx
  have heq : w x = F x * g x := (div_mul_cancel₀ _ hgx.ne').symm
  have hlt : ⟪e, x⟫ < l := hxl.lt_of_ne fun h => by
    have hpx : 0 < w x := heq.symm ▸ mul_pos hpos hgx
    simp [w, mirror_apply he, h] at hpx
  have hAx := (half_lt_self hFz).trans_le (hxf.trans (hub _ hxl hnx))
  have hxr : ‖x‖ < R := by
    have hr := mem_closedBall.mp hx.1.1
    rw [dist_zero_right] at hr
    refine hr.lt_of_ne fun h => ?_
    have hr' := hn x hxl
    have hle : A x ≤ M * ‖x‖ ^ ((2 - N : ℝ) + 1 / 2) := by
      rw [Real.rpow_add hr', ← mul_assoc, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mirror_lt he hl hlt).le)
        (by positivity)
    rw [h] at hle
    exact (hAx.trans_le hle).not_ge hsmall.le
  have hloc : S ∈ 𝓝 x := by
    have hball : closedBall (0 : X) R ∈ 𝓝 x :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr (by rwa [dist_zero_right])))
        ball_subset_closedBall
    have hplane : ∀ᶠ y in 𝓝 x, ⟪e, y⟫ ≤ l :=
      (innerSL ℝ e).continuous.continuousAt.eventually (ge_mem_nhds hlt)
    exact inter_mem (inter_mem hball hplane) ((hAc x hxl).eventually (le_mem_nhds hAx))
  refine ⟨x, F x, hlt, hnx, hpos, heq, ?_⟩
  filter_upwards [hloc] with y hy
  change w y - F x * g y ≤ w x - F x * g x
  rw [heq, sub_self, sub_nonpos]
  exact (div_le_iff₀ (hg _ hy.1.2 (hsn _ hy))).mp (hm hy)

private def restricts (C K l : ℝ) (e x : X) : Prop :=
  ‖x‖ ^ 4 ≤ 4 * C * (1 + Real.sqrt ‖mirror e l x‖) * ‖mirror e l x‖ ^ 2 ∧
  K ^ 2 * correction e l K x * ‖x‖ ^ 4 * Real.sqrt ‖mirror e l x‖ ≤
    C * (1 + Real.sqrt ‖mirror e l x‖)

private lemma clear_weight {d r C f : ℝ} (hd : 0 < d) (hr : 0 < r) (hf : 0 ≤ f)
    (h : 1 / (4 * d ^ 2 * Real.sqrt d) + K ^ 2 * f < C / r ^ 4 * (1 / Real.sqrt d + 1)) :
    r ^ 4 ≤ 4 * C * (1 + Real.sqrt d) * d ^ 2 ∧
      K ^ 2 * f * r ^ 4 * Real.sqrt d ≤ C * (1 + Real.sqrt d) := by
  have h₁ := (le_add_of_nonneg_right (mul_nonneg (sq_nonneg K) hf)).trans h.le
  have h₂ := (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / (4 * d ^ 2 * Real.sqrt d))).trans h.le
  constructor
  · field_simp at h₁
    linarith only [h₁]
  · field_simp at h₂
    linarith only [h₂]

private lemma Inverted.witness (hv : Inverted p M v) (he : ‖e‖ = 1) (hl : l < 0)
    (hK : 0 < K) (hb : bad v e l) :
    ∃ x, ⟪e, x⟫ < l ∧ mirror e l x ≠ 0 ∧ v (mirror e l x) < v x ∧
      restricts (p * M ^ (p - 1)) K l e x := by
  obtain ⟨x, c, hx, hn, hc, heq, hm⟩ := hv.maximum he hl hK hb
  have hd := norm_pos_iff.mpr hn
  have hr := hd.trans (mirror_lt he hl hx)
  obtain ⟨hg, hg'⟩ := weight_laplacian hv.dim he hn K
  obtain ⟨hlo, hhi⟩ := weight_bounds hK hx.le
  have hpos : 0 < weight e l K x := lt_of_lt_of_le (by positivity) hlo
  have hlt : v (mirror e l x) < v x := sub_pos.mp (heq.symm ▸ mul_pos hc hpos)
  refine ⟨x, hx, hn, hlt, clear_weight hd hr (Real.exp_pos _).le ?_⟩
  have hu : ContDiffAt ℝ 2 (v - v ∘ mirror e l) x :=
    (hv.reg _ (norm_pos_iff.mp hr)).sub ((hv.reg _ hn).comp x (mirror_smooth _ _).contDiffAt)
  have hcg : ContDiffAt ℝ 2 (c • weight e l K) x := hg.const_smul c
  have h := laplacian_nonpos_of_isLocalMax
    (f := (v - v ∘ mirror e l) - c • weight e l K) (hu.sub hcg) hm
  rw [hu.laplacian_sub hcg, laplacian_smul c hg, smul_eq_mul] at h
  have hs := hv.strict he hl hx hn hlt.le
  rw [heq, mul_left_comm] at hs
  have hM := hv.bound
  have hp := zero_lt_one.trans hv.power
  have ht := hs.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hhi (by positivity)) hc.le)
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [ht, h, mul_le_mul_of_nonneg_left hg' hc.le]

private lemma radius_bound {C : ℝ} (hc : 0 < C) (he : ‖e‖ = 1) (hl : l < 0)
    (hx : ⟪e, x⟫ < l) (h : restricts C K l e x) : ‖x‖ ≤ 1 + 8 * C := by
  by_cases h₁ : ‖x‖ ≤ 1
  · linarith
  have hr : 1 < ‖x‖ := lt_of_not_ge h₁
  have hd := mirror_lt he hl hx
  have hs : Real.sqrt ‖mirror e l x‖ ≤ ‖x‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by nlinarith⟩
  have hle : ‖x‖ ^ 4 ≤ 4 * C * (2 * ‖x‖) * ‖x‖ ^ 2 := by
    apply h.1.trans
    gcongr
    linarith
  have hr0 : 0 < ‖x‖ := by linarith
  have h' : ‖x‖ ≤ 8 * C := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖x‖ ^ 3 by positivity)
    linarith only [hle]
  linarith

private lemma strict_plane {C L : ℝ} (hc : 0 < C) (he : ‖e‖ = 1) (hL : L < 0)
    (hK : C * (1 + Real.sqrt (1 + 8 * C)) < K ^ 2 * (-L) ^ 4 * Real.sqrt (-L))
    (hl : l ≤ L) (hx : ⟪e, x⟫ ≤ l) (hr : ‖x‖ ≤ 1 + 8 * C) (h : restricts C K l e x) :
    ⟪e, x⟫ < l ∧ mirror e l x ≠ 0 := by
  have hxl : -L ≤ ‖x‖ := (neg_le_neg hl).trans (normal_le he hx)
  have hn := (neg_pos.mpr hL).trans_le hxl
  constructor
  · apply hx.lt_of_ne
    intro heq
    have h₂ := h.2
    have hm : mirror e l x = x := by simp [mirror_apply he, heq]
    have hcor : correction e l K x = 1 := by simp [correction, heq]
    rw [hm, hcor, mul_one] at h₂
    have hl' := neg_pos.mpr hL
    apply hK.not_ge
    calc
      _ ≤ K ^ 2 * ‖x‖ ^ 4 * Real.sqrt ‖x‖ := by gcongr
      _ ≤ _ := h₂
      _ ≤ _ := by gcongr
  · intro hz
    have h₁ := h.1
    rw [hz, norm_zero] at h₁
    exact (show 0 < ‖x‖ ^ 4 by positivity).not_ge (by simpa using h₁)

private lemma restricts_limit {a : ℕ → ℝ} {y : ℕ → X} {C : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) (hy : Tendsto y atTop (𝓝 x))
    (h : ∀ n, restricts C K (a n) e (y n)) : restricts C K l e x := by
  have hclosed : IsClosed {z : ℝ × X | restricts C K z.1 e z.2} := by
    have hm : Continuous (fun z : ℝ × X => ‖mirror e z.1 z.2‖) := (mirror_cont e).norm
    have hc : Continuous (fun z : ℝ × X => correction e z.1 K z.2) := by
      unfold correction
      fun_prop
    let d := fun z : ℝ × X => ‖mirror e z.1 z.2‖
    let r := fun z : ℝ × X => ‖z.2‖
    have hd : Continuous d := hm
    have hr : Continuous r := continuous_snd.norm
    change IsClosed ({z : ℝ × X | r z ^ 4 ≤ 4 * C * (1 + Real.sqrt (d z)) * d z ^ 2} ∩
      {z : ℝ × X | K ^ 2 * correction e z.1 K z.2 * r z ^ 4 * Real.sqrt (d z) ≤
        C * (1 + Real.sqrt (d z))})
    exact (isClosed_le (hr.pow 4)
      ((continuous_const.mul (continuous_const.add hd.sqrt)).mul (hd.pow 2))).inter
      (isClosed_le (((continuous_const.mul hc).mul (hr.pow 4)).mul hd.sqrt)
        (continuous_const.mul (continuous_const.add hd.sqrt)))
  have hevent : ∀ᶠ n in atTop, (a n, y n) ∈ {z : ℝ × X | restricts C K z.1 e z.2} :=
    Eventually.of_forall h
  have hmem := hclosed.mem_of_tendsto (ha.prodMk_nhds hy) hevent
  exact hmem

private lemma Inverted.contact (hv : Inverted p M v) (he : ‖e‖ = 1) (hl : l < 0)
    (hb : ∀ a, a < l → ¬bad v e a) (hx : ⟪e, x⟫ < l) (hn : mirror e l x ≠ 0) :
    v x < v (mirror e l x) := by
  have hle (z : X) (hz : ⟪e, z⟫ < l) (hne : mirror e l z ≠ 0) : v z ≤ v (mirror e l z) := by
    have hc : Continuous (fun a => mirror e a z) := by unfold mirror; fun_prop
    have ht : Tendsto (fun a => mirror e a z) (𝓝[<] l) (𝓝 (mirror e l z)) :=
      hc.continuousWithinAt.tendsto
    apply ge_of_tendsto ((hv.reg _ hne).continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_ne_nhds hne),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)] with a ha ha' ha''
    exact le_of_not_gt fun h => hb a ha ⟨z, ha'', ha', h⟩
  apply (hle x hx hn).lt_of_ne
  intro heq
  have hpos := (neg_pos.mpr hl).trans_le (normal_le he hx.le)
  have hr : ContDiffAt ℝ 2 (v - v ∘ mirror e l) x :=
    (hv.reg _ (norm_pos_iff.mp hpos)).sub ((hv.reg _ hn).comp x (mirror_smooth _ _).contDiffAt)
  have hmax : IsLocalMax (v - v ∘ mirror e l) x := by
    have hs : ∀ᶠ y in 𝓝 x, ⟪e, y⟫ < l := (innerSL ℝ e).continuous.continuousAt.eventually
      (gt_mem_nhds hx)
    filter_upwards [hs, (mirror_smooth e l).continuous.continuousAt.eventually
      (eventually_ne_nhds hn)] with y hy hy'
    change v y - v (mirror e l y) ≤ v x - v (mirror e l x)
    rw [heq, sub_self]
    exact sub_nonpos.mpr (hle _ hy hy')
  have h := hv.strict he hl hx hn heq.ge
  rw [heq, sub_self, mul_zero] at h
  exact h.not_ge (neg_nonneg.mpr (laplacian_nonpos_of_isLocalMax hr hmax))

private lemma Inverted.compare (hv : Inverted p M v) (he : ‖e‖ = 1) (hl : l < 0) :
    ¬bad v e l := by
  intro hb
  let C := p * M ^ (p - 1)
  have hC : 0 < C := mul_pos (zero_lt_one.trans hv.power) (Real.rpow_pos_of_pos hv.bound _)
  let R := 1 + 8 * C
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < -l := neg_pos.mpr hl
  let B := C * (1 + Real.sqrt R) / ((-l) ^ 4 * Real.sqrt (-l))
  have hB : 0 < B := by unfold B; positivity
  let K := Real.sqrt B + 1
  have hK : 0 < K := by unfold K; positivity
  have hk : C * (1 + Real.sqrt R) < K ^ 2 * (-l) ^ 4 * Real.sqrt (-l) := by
    rw [mul_assoc (K ^ 2), ← div_lt_iff₀ (by positivity)]
    change B < (Real.sqrt B + 1) ^ 2
    nlinarith [Real.sq_sqrt hB.le, Real.sqrt_nonneg B]
  let S := {a : ℝ | a ≤ l ∧ bad v e a}
  have hS : l ∈ S := ⟨le_rfl, hb⟩
  have hbelow : BddBelow S := by
    refine ⟨-R, ?_⟩
    intro a ha
    have hn := ha.1.trans_lt hl
    obtain ⟨x, hx, _, _, hr⟩ := hv.witness he hn hK ha.2
    have hr' : ‖x‖ ≤ R := radius_bound hC he hn hx hr
    linarith [normal_le he hx.le]
  let L := sInf S
  have hLl : L ≤ l := csInf_le hbelow hS
  have hLn := hLl.trans_lt hl
  obtain ⟨a, _, ha, hm⟩ := exists_seq_tendsto_sInf ⟨l, hS⟩ hbelow
  choose y hy hy' hbad hw using fun n => hv.witness he ((hm n).1.trans_lt hl) hK (hm n).2
  have hyr (i) : ‖y i‖ ≤ R := radius_bound hC he ((hm i).1.trans_lt hl) (hy i) (hw i)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : X) R).tendsto_subseq
    (x := y) (fun i => mem_closedBall.mpr (by rw [dist_zero_right]; exact hyr i))
  have hl' : Tendsto (a ∘ φ) atTop (𝓝 L) := ha.comp hφ.tendsto_atTop
  have hx' : ⟪e, x⟫ ≤ L := le_of_tendsto_of_tendsto
    ((innerSL ℝ e).continuous.continuousAt.tendsto.comp hlim) hl'
      (Eventually.of_forall fun i => (hy (φ i)).le)
  have hr : ‖x‖ ≤ R := by simpa using mem_closedBall.mp hx
  obtain ⟨hlt, hn⟩ := strict_plane hC he hl hk hLl hx' hr
    (restricts_limit hl' hlim (fun i => hw (φ i)))
  have hbefore (b : ℝ) (h : b < L) : ¬bad v e b := fun hbad =>
    h.not_ge (csInf_le hbelow (show b ∈ S from ⟨h.le.trans hLl, hbad⟩))
  have hr' := norm_pos_iff.mp ((neg_pos.mpr hLn).trans_le (normal_le he hlt.le))
  have h₁ := (hv.reg _ hr').continuousAt.tendsto.comp hlim
  have h₂ := (hv.reg _ hn).continuousAt.tendsto.comp
    (((mirror_cont e).continuousAt (x := (L, x))).tendsto.comp (hl'.prodMk_nhds hlim))
  exact (hv.contact he hLn hbefore hlt hn).not_ge
    (le_of_tendsto_of_tendsto h₂ h₁ (Eventually.of_forall fun i => (hbad (φ i)).le))

private lemma Inverted.antipodal (hv : Inverted p M v) (hx : x ≠ 0) : v x ≤ v (-x) := by
  let e := -(‖x‖⁻¹ • x)
  have hn := norm_pos_iff.mpr hx
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
      inv_mul_cancel₀ hn.ne']
  have hinner : ⟪e, x⟫ = -‖x‖ := by
    unfold e
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hR : mirror e 0 x = -x := by
    rw [mirror_apply he, hinner]
    unfold e
    rw [smul_neg, smul_smul, show (2 * (0 - -‖x‖)) * ‖x‖⁻¹ = 2 by field_simp; ring]
    module
  have hc : Continuous (fun a => mirror e a x) := by unfold mirror; fun_prop
  have ht : Tendsto (fun a => mirror e a x) (𝓝[<] 0) (𝓝 (-x)) := by
    rw [← hR]
    exact hc.continuousWithinAt.tendsto
  apply ge_of_tendsto ((hv.reg _ (neg_ne_zero.mpr hx)).continuousAt.tendsto.comp ht)
  have hx' : ⟪e, x⟫ < 0 := hinner.trans_lt (neg_neg_of_pos hn)
  filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_ne_nhds (neg_ne_zero.mpr hx)),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx')] with a ha ha' ha''
  exact le_of_not_gt fun h => hv.compare he (show a < 0 from ha) ⟨x, ha'', ha', h⟩

private lemma steady_constant (hN : 3 ≤ N) (hp : 1 < p) (hs : p * (N - 2 : ℝ) < N + 2)
    (hu : ContDiff ℝ 2 v) (hpos : ∀ x, 0 < v x) (hb : ∀ x, v x ≤ M)
    (he : ∀ x, -Δ v x = v x ^ p) (x y : X) : v x ≤ v y := by
  by_cases hxy : x = y
  · rw [hxy]
  let a := (2 : ℝ)⁻¹ • (x + y)
  let z := (2 : ℝ)⁻¹ • (x - y)
  let f := fun t => v (a + t)
  have hreg : ContDiff ℝ 2 f := hu.comp (contDiff_const.add contDiff_id)
  have hfn (t) : 0 < f t := hpos _
  have hfe (t) : -Δ f t = f t ^ p := by
    have h := he (a + t)
    simpa only [f, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_left] using h
  have hi : Inverted p M (kelvin f) := by
    refine ⟨hN, hp, hs, (hpos 0).trans_le (hb _), fun _ ht => kelvin_smooth hreg ht,
      ?_, ?_, fun _ ht => kelvin_equation hreg (fun t => (hfn t).le) hfe ht⟩
    · intro t ht
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _) (hfn _)
    · intro t _
      rw [kelvin, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  have hz : z ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hxy)
  let t := inversion 0 1 z
  have ht : t ≠ 0 := fun h => hz ((inversion_eq_center (by norm_num : (1 : ℝ) ≠ 0)).mp h)
  have ht' : inversion 0 1 t = z := inversion_inversion _ one_ne_zero _
  have hneg : inversion 0 1 (-t) = -z := by
    rw [← ht']
    simp [inversion]
  have hv := hi.antipodal ht
  rw [kelvin, kelvin, norm_neg, ht', hneg] at hv
  have h := le_of_mul_le_mul_left hv (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht) _)
  unfold f at h
  rwa [show a + z = x by unfold a z; module, show a + -z = y by unfold a z; module] at h

/-- In the strict subcritical range `p(N-2) < N+2`, `p > 1`,
no bounded nonnegative entire `C²` solution of `-Δu = u^p` can take value one at zero. -/
public theorem noSteady_subcritical (hp : 1 < p) (hs : p * (N - 2 : ℝ) < N + 2) :
    NoSteady N p := by
  by_cases hN : N ≤ 2
  · exact noSteady_low hp hN
  intro u hu h0 hn hb he
  obtain ⟨M, hM⟩ := hb
  have hsuper (x) : Δ u x ≤ 0 := neg_nonneg.mp ((he x).symm ▸ Real.rpow_nonneg (hn x) p)
  have h := steady_constant (by omega) hp hs hu (positive_of_superharmonic hu hn hsuper h0) hM he
  have eq : u = fun _ => 1 := funext fun x => (le_antisymm (h x 0) (h 0 x)).trans h0
  have := he 0
  simp [eq] at this

end MathlibExt.Analysis.PDE.EntireHeatThreshold
