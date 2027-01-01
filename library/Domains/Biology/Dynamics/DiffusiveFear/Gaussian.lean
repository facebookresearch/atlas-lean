/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Reflection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FunProp

/-!
# Positive-time kernels and their regularity away from the diagonal

Extending the reflected term by zero for nonpositive time keeps it smooth at
interior observation points: wherever the cutoff can contribute, the reflected
point is separated from the source. This also controls spatial derivatives of
the defect on compact subsets of the interior.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology InnerProductSpace Metric Laplacian Real
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.PDE.HeatKernel

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private def flat (a t : ℝ) := if 0 < t then t ^ a * exp (-t⁻¹) else 0

private lemma flat_deriv (a t : ℝ) :
    HasDerivAt (flat a) (a * flat (a - 1) t + flat (a - 1 - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have he : flat a =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with x hx using ite_eq_right (not_lt.mpr hx.le)
    simpa only [flat, ite_eq_right (not_lt.mpr ht.le), mul_zero, add_zero] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  · simp only [flat, lt_self_iff_false, ite_false, mul_zero, add_zero]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [slope_def_field, flat, not_lt.mpr (le_of_lt (show t < 0 from ht))]
    · have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(a - 1)) 1
        zero_lt_one).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      refine he.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      simp only [Function.comp_apply, slope_def_field, flat, ite_eq_left ht, lt_self_iff_false,
        ite_false, sub_zero, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv,
        Real.rpow_sub_one ht.ne', neg_one_mul]
      ring_nf
  · have he : flat a =ᶠ[𝓝 t] fun x : ℝ => x ^ a * exp (-x⁻¹) := by
      filter_upwards [lt_mem_nhds ht] with x hx using ite_eq_left hx
    have hd := (Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')).fun_mul
      ((hasDerivAt_inv ht.ne').fun_neg.exp)
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    simp only [flat, ite_eq_left ht, Real.rpow_sub_one ht.ne', neg_neg]
    field_simp

private lemma flat_smooth (a : ℝ) : ContDiff ℝ ∞ (flat a) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (flat_deriv a t).continuousAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (flat_deriv a t).differentiableAt, by simp, ?_⟩
    rw [show deriv (flat a) = fun t => a * flat (a - 1) t + flat (a - 1 - 1) t from
      funext fun t => (flat_deriv a t).deriv]
    exact (contDiff_const.mul (ih _)).add (ih _)

private lemma away {s : ℝ} {z : X} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X => if 0 < p.1 then heatKernel X p.1 p.2 else 0) (s,z) := by
  let a := -(Module.finrank ℝ X : ℝ) / 2
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × X => ‖p.2‖ ^ 2) (s,z) :=
    (contDiff_snd.norm_sq ℝ).contDiffAt
  have hz2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  have h := ((contDiffAt_const (c := π)).mul hq).rpow_const_of_ne (p := a)
    (mul_pos Real.pi_pos hz2).ne'
  have hf := (flat_smooth a).contDiffAt.comp (s,z)
    (((contDiffAt_const (c := (4 : ℝ))).mul contDiffAt_fst).div hq hz2.ne')
  refine (h.mul hf).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuousAt.eventually (lt_mem_nhds hz2)] with p hp
  change 0 < ‖p.2‖ ^ 2 at hp
  simp only [Function.comp_apply, Pi.div_apply, flat, heatKernel]
  have hn : ‖p.2‖ ≠ 0 := by intro h; simp [h] at hp
  split_ifs with h₁ h₂ h₂
  · rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show π * ‖p.2‖ ^ 2 * (4 * p.1 / ‖p.2‖ ^ 2) = 4 * π * p.1 by field_simp,
      inv_div, ← neg_div]
  · exact (h₂ (div_pos (mul_pos (by norm_num) h₁) hp)).elim
  · exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp h₁)) hp.le) h₂).elim
  · rw [mul_zero]

section Differential

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Differential of a kernel in the observation point, at fixed time and source. -/
def dx (K : ℝ → X → X → B) (t : ℝ) (x y : X) := fderiv ℝ (fun w => K t w y) x

/-- Smooth joint dependence of a kernel on time, observation point and source at `(t,x,y)`. -/
def SmoothAt (K : ℝ → X → X → B) (t : ℝ) (x y : X) : Prop :=
  ContDiffAt ℝ ∞ (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2) (t,x,y)

variable {K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → B} {t : ℝ}
  {x y : EuclideanSpace ℝ (Fin n)}

/-- Joint smoothness of a kernel at a triple implies the same for its spatial differential. -/
theorem SmoothAt.dx (h : SmoothAt K t x y) : SmoothAt (DiffusiveFear.dx K) t x y := by
  let F := fun (p : ℝ × X × X) (w : X) => K p.1 w p.2.2
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) ((t,x,y),x) :=
    (ContDiffAt.comp (g := fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)
      (f := fun p : (ℝ × X × X) × X => (p.1.1, p.2, p.1.2.2)) _ h (by fun_prop))
  exact hf.fderiv (f := F) (g := fun p : ℝ × X × X => p.2.1) (m := ∞) (by fun_prop) (by simp)

/-- A jointly smooth kernel is smooth in the observation point at the given triple. -/
theorem SmoothAt.space (h : SmoothAt K t x y) :
    ContDiffAt ℝ ∞ (fun w => K t w y) x := by
  unfold SmoothAt at h
  exact h.comp (f := fun w => (t,w,y)) x (by fun_prop)

/-- Joint smoothness at a triple implies joint smoothness of the derivative in time there. -/
theorem SmoothAt.time (h : SmoothAt K t x y) :
    SmoothAt (fun s z w => deriv (fun r => K r z w) s) t x y := by
  let F := fun (p : ℝ × X × X) (w : ℝ) => K w p.2.1 p.2.2
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) ((t,x,y),t) :=
    (ContDiffAt.comp (g := fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)
      (f := fun p : (ℝ × X × X) × ℝ => (p.2, p.1.2)) _ h (by fun_prop))
  exact (hf.fderiv (g := Prod.fst) (m := ∞) (by fun_prop) (by simp)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))

/-- Joint smoothness at a triple implies joint smoothness of the spatial Laplacian there. -/
theorem SmoothAt.lap (h : SmoothAt K t x y) :
    SmoothAt (fun s z w => Δ (fun v => K s v w) z) t x y := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  unfold SmoothAt
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hh := h.dx.dx
  unfold SmoothAt at hh
  exact ContDiffAt.sum (fun i _ => (hh.clm_apply (contDiffAt_const (c := e i))).clm_apply
    (contDiffAt_const (c := e i)))

end Differential

/-- Direct heat kernel at diffusion time `d*t` and displacement `x - y`. -/
def direct (d t : ℝ) (x y : X) := heatKernel X (d * t) (x - y)

variable {d t : ℝ} {x y : EuclideanSpace ℝ (Fin n)}

/-- The direct kernel is jointly smooth for positive diffusivity and time. -/
theorem smooth_direct (hd : 0 < d) (ht : 0 < t) (x y : X) : SmoothAt (direct d) t x y := by
  unfold SmoothAt direct heatKernel
  have h₁ : 4 * π * (d * t) ≠ 0 := by positivity
  have h₂ : 4 * (d * t) ≠ 0 := by positivity
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × X × X => ‖p.2.1 - p.2.2‖ ^ 2) (t,x,y) :=
    ((show ContDiff ℝ ∞ (fun p : ℝ × X × X => p.2.1 - p.2.2) by fun_prop).norm_sq ℝ).contDiffAt
  refine ContDiffAt.mul (ContDiffAt.rpow_const_of_ne (by fun_prop) h₁) ?_
  exact (hq.neg.div (by fun_prop) h₂).exp

namespace Collar

variable (c : Collar Ω ρ)

/-- The reflected term extended by zero to nonpositive times. -/
def mirror (d t : ℝ) (x y : X) : ℝ := if 0 < t then c.reflected d t x y else 0

/-- The sum of the direct term and the reflected term with cutoff. -/
def kernel (d t : ℝ) (x y : X) := direct d t x y + c.mirror d t x y

/-- Defect in the heat equation due to the reflected term, using its zero extension. -/
def error (d t : ℝ) (x y : X) :=
  deriv (fun s => c.mirror d s x y) t - d * Δ (fun w => c.mirror d t w y) x

/-- For positive diffusivity, the reflected term is jointly smooth at positive times
and also at every time for interior observation points and sources in the closure. -/
theorem smooth_mirror (hd : 0 < d) (h : 0 < t ∨ x ∈ Ω ∧ y ∈ closure Ω) :
    SmoothAt (c.mirror d) t x y := by
  unfold SmoothAt
  have hχ := c.smoothχ
  have hr := c.smoothR
  have hχ' : ContDiffAt ℝ ∞ (fun p : ℝ × X × X => c.χ p.2.1) (t,x,y) := by fun_prop
  rcases h with ht | ⟨hx,hy⟩
  · have hd' := smooth_direct hd ht (c.R x) y
    unfold SmoothAt at hd'
    refine (hχ'.mul (hd'.comp (f := fun p : ℝ × X × X => (p.1, c.R p.2.1, p.2.2))
      _ (by fun_prop))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ht)] with p hp
    exact ite_eq_left hp
  by_cases hs : x ∈ tsupport c.χ
  · have hn : c.R x - y ≠ 0 := by
      intro he
      have hsep := c.sep x (subset_closure hx) hs y hy
      change |ρ x| ≤ c.L * ‖c.R x - y‖ at hsep
      have hneg : ρ x < 0 := by rwa [c.domain] at hx
      rw [he, norm_zero, mul_zero, abs_of_neg hneg] at hsep
      linarith
    refine ContDiffAt.congr_of_eventuallyEq (hχ'.mul ((away (s := d * t) hn).comp
      (f := fun p : ℝ × X × X => (d * p.1, c.R p.2.1 - p.2.2)) _ (by fun_prop))) ?_
    filter_upwards with p
    simp only [mirror, reflected, Function.comp_apply, mul_pos_iff_of_pos_left hd, mul_ite,
      mul_zero]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have ht' : ContinuousAt (fun p : ℝ × X × X => p.2.1) (t,x,y) := by fun_prop
    filter_upwards [ht'.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)] with p hp
    simp [mirror, reflected, hp]

/-- The sum kernel is jointly smooth for positive diffusivity and time. -/
theorem smooth_kernel (hd : 0 < d) (ht : 0 < t) (x y : X) : SmoothAt (c.kernel d) t x y := by
  exact ContDiffAt.add (smooth_direct hd ht x y) (c.smooth_mirror hd (Or.inl ht))

/-- For positive diffusivity the defect is jointly smooth at positive times, and for
interior observation points and sources in the closure it is smooth at every time. -/
theorem smooth_error (hd : 0 < d) (h : 0 < t ∨ x ∈ Ω ∧ y ∈ closure Ω) :
    SmoothAt (c.error d) t x y := by
  have hm := c.smooth_mirror hd h
  exact ContDiffAt.sub hm.time (contDiffAt_const.mul hm.lap)

/-- At positive times the extended defect is the original reflected heat defect. -/
theorem error_eq (d : ℝ) (ht : 0 < t) (x y : X) : c.error d t x y =
    deriv (fun s => c.reflected d s x y) t - d * Δ (fun w => c.reflected d t w y) x := by
  have he : (fun s => c.mirror d s x y) =ᶠ[𝓝 t] fun s => c.reflected d s x y := by
    filter_upwards [lt_mem_nhds ht] with s hs using ite_eq_left hs
  unfold error
  rw [he.deriv_eq]
  simp only [mirror, ite_eq_left ht]

/-- For positive diffusivity and time, the sum kernel has zero normal derivative
at every boundary point for every source. -/
theorem kernel_normal (hd : 0 < d) (ht : 0 < t) (hx : x ∈ frontier Ω) (y : X) :
    dx (c.kernel d) t x y (gradient ρ x) = 0 := by
  have h : ContDiff ℝ ∞ (fun w => direct d t w y) :=
    contDiff_iff_contDiffAt.mpr fun w => (smooth_direct hd ht w y).space
  simp only [dx, kernel, mirror, ite_eq_left ht]
  exact c.cancel h hx

/-- On any compact set of observation points and for positive diffusivity, the first
spatial derivative of the sum kernel for `0 < t ≤ 1` is bounded uniformly in the source
by `A / √t` times the sum of the two unweighted kernels at double diffusion time. -/
theorem kernel_gradient (hd : 0 < d) {S : Set X} (hs : IsCompact S) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ y : X,
      ‖dx (c.kernel d) t x y‖ ≤ A / √t *
        (heatKernel X (2 * (d * t)) (x - y) + heatKernel X (2 * (d * t)) (c.R x - y)) := by
  obtain ⟨A, hA, ha⟩ := gaussian_loss (n := n) hd
  obtain ⟨B, hb⟩ := hs.exists_bound_of_continuousOn
    (c.smoothR.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn
    (c.smoothχ.continuous_fderiv (by simp)).continuousOn
  let U := 1 + |B| + |C|
  have hu : 1 ≤ U := by unfold U; linarith [abs_nonneg B, abs_nonneg C]
  have hp : 0 < U := by linarith
  refine ⟨U * A, by positivity, fun t ht x hx y => ?_⟩
  let F := heatKernel X (d * t)
  let H := heatKernel X (2 * (d * t))
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp
  have hD := hF.differentiable (by simp)
  have hg := (hD (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hr := (hD (c.R x - y)).hasFDerivAt.comp x
    ((c.smoothR.differentiable (by simp) x).hasFDerivAt.sub_const y)
  have hsum := hg.fun_add ((c.smoothχ.differentiable (by simp) x).hasFDerivAt.fun_mul hr)
  have h₁ : ‖fderiv ℝ F (x - y)‖ ≤ A / √t * H (x - y) := by
    refine le_trans ?_ (ha t ht (x - y))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have h₂ : ‖F (c.R x - y)‖ + ‖fderiv ℝ F (c.R x - y)‖ ≤ A / √t * H (c.R x - y) :=
    (le_add_of_nonneg_right (by positivity)).trans (ha t ht _)
  simp only [dx, kernel, mirror, ite_eq_left ht.1, reflected, direct]
  rw [show fderiv ℝ (fun z => F (z - y) + c.χ z * F (c.R z - y)) x = _ from hsum.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_id]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (c.rangeχ x).1]
  have hr' := (hb x hx).trans (le_abs_self _)
  have hc' := (hc x hx).trans (le_abs_self _)
  have hχ := (c.rangeχ x).2
  have hχ0 := (c.rangeχ x).1
  have hru : ‖fderiv ℝ c.R x‖ ≤ U := by unfold U; linarith [abs_nonneg C]
  have hcu : ‖fderiv ℝ c.χ x‖ ≤ U := by unfold U; linarith [abs_nonneg B]
  calc
    _ ≤ U * ‖fderiv ℝ F (x - y)‖ + (1 * (‖fderiv ℝ F (c.R x - y)‖ * U) +
        ‖F (c.R x - y)‖ * U) := by
      refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) hu) (add_le_add ?_ ?_)
      · exact mul_le_mul hχ (((fderiv ℝ F (c.R x - y)).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left hru (norm_nonneg _))) (norm_nonneg _) zero_le_one
      · exact mul_le_mul_of_nonneg_left hcu (norm_nonneg _)
    _ = U * (‖fderiv ℝ F (x - y)‖ + (‖F (c.R x - y)‖ + ‖fderiv ℝ F (c.R x - y)‖)) := by ring
    _ ≤ U * (A / √t * H (x - y) + A / √t * H (c.R x - y)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le
    _ = U * A / √t * (H (x - y) + H (c.R x - y)) := by ring

/-- Uniform local bound on the spatial derivative of the reflected defect, for positive
`d`, times from zero through one, observations in a compact subset of the domain, and
sources in the closure. -/
theorem interior_gradient (hd : 0 < d) {S : Set X} (hs : IsCompact S) (h : S ⊆ Ω) :
    ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ y ∈ closure Ω, ‖dx (c.error d) t x y‖ ≤ A := by
  have hc : ContinuousOn (fun p : ℝ × X × X => dx (c.error d) p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ S ×ˢ closure Ω) := by
    intro p hp
    have hm := (c.smooth_error (t := p.1) hd (Or.inr ⟨h hp.2.1, hp.2.2⟩)).dx
    exact (ContDiffAt.continuousAt hm).continuousWithinAt
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod (hs.prod c.compact)).exists_bound_of_continuousOn hc
  exact ⟨A, fun t ht x hx y hy => hA (t,x,y) ⟨ht,hx,hy⟩⟩

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
