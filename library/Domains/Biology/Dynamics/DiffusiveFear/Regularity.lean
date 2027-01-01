/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Resolvent
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Regularity of the short-time solution

First derivatives are integrable up to the boundary. On compact subsets of the
interior the same estimate holds for the derivative of the defect. Consequently
the corrected source is spatially Lipschitz there, with only the initial inverse
square-root loss. Subtracting its value at the observation point then makes the
second spatial derivatives integrable as well.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology Metric Real MeasureTheory InnerProductSpace Laplacian
open scoped NNReal ContDiff
open MathlibExt.Analysis.PDE.HeatKernel

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "D" => fderiv ℝ
variable {Ω S : Set (EuclideanSpace ℝ (Fin n))} {ρ f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {d C M B h t : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Initial and accumulated spatial actions of the same kernel. -/
private def layer {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Set X) (K : ℝ → X → X → V) (f : X → ℝ) (g : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  act Ω K f t x + past Ω K g t x

namespace Collar

variable (c : Collar Ω ρ)

section First

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → V}

include c

/-- A regular spatial action on bounded data is jointly continuous for positive times. -/
private lemma act_cont (hk : Regular K) (hf : Data Ω M f) {T : Set ℝ} (hT : T ⊆ Ioi 0) (S : Set X) :
    ContinuousOn (Function.uncurry (act Ω K f)) (T ×ˢ S) := by
  intro q hq
  exact c.tendsto_act (l := 𝓝[T ×ˢ S] q) (F := fun _ => f) (f := f)
    (u := Prod.fst) (z := Prod.snd) hk (hT hq.1) continuous_fst.continuousWithinAt
    continuous_snd.continuousWithinAt (Eventually.of_forall fun _ => hf)
    (Eventually.of_forall fun _ => tendsto_const_nhds)

/-- For an estimated kernel, bounded input and a weighted source, their combined
action is jointly continuous on `(0,h] × S` for `h ≤ 1`. -/
private lemma layer_cont (hk : Estimate Ω S K C) (hf : Data Ω M f) (hg : Source Ω h B g)
    (hh : h ≤ 1) :
    ContinuousOn (Function.uncurry (layer Ω K f g)) (Ioc 0 h ×ˢ S) := by
  exact (c.act_cont hk.reg hf Ioc_subset_Ioi_self S).add (c.past_cont hk hg hh)

/-- The combined action of an estimated kernel on bounded initial data and a weighted
source is bounded in norm by `C(M + 4B)/√t` at `0 < t ≤ h ≤ 1` on `S`. -/
private lemma layer_bound (hk : Estimate Ω S K C) (hf : Data Ω M f) (hg : Source Ω h B g)
    (hh : h ≤ 1) (ht : t ∈ Ioc 0 h) (hx : x ∈ S) :
    ‖layer Ω K f g t x‖ ≤ C * (M + 4 * B) / √t := by
  have hp := ht.1
  have h₁ := hk.le t ⟨hp, ht.2.trans hh⟩ x hx hf
  have h₂ := c.past_le hk hg hh ht hx
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hle := Real.sqrt_le_one.mpr (ht.2.trans hh)
  have hC := hk.nonneg
  have hB := hg.nonneg
  field_simp
  nlinarith [mul_le_of_le_one_right (show 0 ≤ 4 * C * B by positivity) hle]

private lemma layer_space (hk : Estimate Ω S K C) {A : ℝ} (hD : Estimate Ω S (dx K) A)
    (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1) (ht : t ∈ Ioc 0 h) (hx : S ∈ 𝓝 x) :
    HasFDerivAt (layer Ω K f g t) (layer Ω (dx K) f g t x) x := by
  refine (c.act_space hk.reg hf ht.1 x).fun_add ?_
  have hx' := mem_of_mem_nhds hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w s => act Ω K (g s) (t - s) w)
    (F' := fun w s => act Ω (dx K) (g s) (t - s) w) (bound := fun s => A * B * weight t s)
    hx ?_ (c.past_integrable hk hg hh ht hx')
    (c.past_integrable hD hg hh ht hx').aestronglyMeasurable ?_
    ((weight_integral ht.1).1.const_mul _) ?_
  · filter_upwards [hx] with w hw using (c.past_integrable hk hg hh ht hw).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w hw using
      c.past_bound hD hg hh ht hw hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs w _ using
      c.act_space hk.reg (hg.data c.isOpen ⟨hs.1,hs.2.le.trans ht.2⟩) (sub_pos.mpr hs.2) w

end First

private lemma estimate_grad (hd : 0 < d) (hs : IsCompact S) :
    ∃ A, Estimate Ω S (dx (c.kernel d)) A := by
  obtain ⟨A,hA,ha⟩ := c.act_gradient_le hd hs
  exact ⟨A,(c.estimate_kernel hd S).reg.spatial,hA.le,ha⟩

private lemma estimate_grad_error (hd : 0 < d) (hs : IsCompact S) (hs' : S ⊆ Ω) :
    ∃ A, Estimate Ω S (dx (c.error d)) A := by
  obtain ⟨A,hA⟩ := c.interior_gradient hd hs hs'
  have hr : Regular (c.error d) := fun _ ht _ _ => c.smooth_error hd (Or.inl ht)
  refine ⟨volume.real Ω * |A|,hr.spatial,by positivity,fun t ht x hx M f hf => ?_⟩
  refine (c.act_le hf (integrableOn_const (C := |A|) c.finite) fun y hy =>
    (hA _ (Ioc_subset_Icc_self ht) _ hx y (subset_closure hy)).trans (le_abs_self _)).trans ?_
  have hp := ht.1
  rw [setIntegral_const, smul_eq_mul, mul_comm M]
  apply mul_le_mul_of_nonneg_right _ hf.nonneg
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr ht.2)

private lemma spatial (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (x : X) : HasFDerivAt (layer Ω (c.kernel d) f g t)
      (layer Ω (dx (c.kernel d)) f g t x) x := by
  obtain ⟨_,ha⟩ := c.estimate_grad hd (isCompact_closedBall x 1)
  exact c.layer_space (c.estimate_kernel hd _) ha hf hg hh ht (closedBall_mem_nhds x zero_lt_one)

private lemma smooth_slice (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) : ContDiff ℝ 1 (layer Ω (c.kernel d) f g t) := by
  have h := c.spatial hd hf hg hh ht
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rw [show D (layer Ω (c.kernel d) f g t) = layer Ω (dx (c.kernel d)) f g t from
    funext fun x => (h x).fderiv]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨_,ha⟩ := c.estimate_grad hd (isCompact_closedBall x 1)
  exact ((c.layer_cont ha hf hg hh).uncurry_left _ ht).continuousAt
    (closedBall_mem_nhds x zero_lt_one)

private lemma neumann (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (hx : x ∈ frontier Ω) :
    fderivWithin ℝ (layer Ω (c.kernel d) f g t) (closure Ω) x (gradient ρ x) = 0 := by
  have hx' := frontier_subset_closure hx
  obtain ⟨_,ha⟩ := c.estimate_grad hd c.compact
  rw [(c.spatial hd hf hg hh ht x).hasFDerivWithinAt.fderivWithin (c.uniqueDiff x hx'),
    layer, add_apply, c.act_normal hd hf ht.1 hx, zero_add, past,
    ContinuousLinearMap.integral_apply (c.past_integrable ha hg hh ht hx')]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using
    c.act_normal hd (hg.data c.isOpen ⟨hs.1,hs.2.le.trans ht.2⟩) (sub_pos.mpr hs.2) hx

private lemma local_estimates (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hs : IsCompact S) (ho : S ⊆ Ω) (hc : Convex ℝ S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 h, ∀ x ∈ S, ∀ y ∈ S,
      ‖layer Ω (c.kernel d) f g t y - layer Ω (c.kernel d) f g t x‖ ≤ A / √t * ‖y - x‖ ∧
      ‖layer Ω (c.error d) f g t y - layer Ω (c.error d) f g t x‖ ≤ A / √t * ‖y - x‖ := by
  obtain ⟨U,hu,hsu,huo,hk⟩ := exists_open_between_and_isCompact_closure hs c.isOpen ho
  obtain ⟨A,hA⟩ := c.estimate_grad hd hk
  obtain ⟨D',hD⟩ := c.estimate_grad_error hd hk huo
  obtain ⟨E,hE⟩ := c.estimate_error hd
  have he : Estimate Ω (closure U) (c.error d) E := ⟨hE.reg,hE.nonneg,
    fun t ht x hx => hE.le t ht x (subset_closure (huo hx))⟩
  have hu' : ∀ z ∈ S, closure U ∈ 𝓝 z := fun z hz =>
    mem_of_superset (hu.mem_nhds (hsu hz)) subset_closure
  have hM := hf.nonneg
  have hB := hg.nonneg
  have hp := hA.nonneg
  have hq := hD.nonneg
  refine ⟨max (A * (M + 4 * B)) (D' * (M + 4 * B)), by positivity, ?_⟩
  intro t ht x hx y hy
  constructor
  · refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (c.spatial hd hf hg hh ht z).hasFDerivWithinAt) ?_ hx hy
    intro z hz
    exact (c.layer_bound hA hf hg hh ht (subset_closure (hsu hz))).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (c.layer_space he hD hf hg hh ht (hu' z hz)).hasFDerivWithinAt) ?_ hx hy
    intro z hz
    exact (c.layer_bound hD hf hg hh ht (subset_closure (hsu hz))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

private lemma corrected_local {p : Model} {F : X → Fin 2 → ℝ} {G : ℝ → X → Fin 2 → ℝ}
    (hf : p.Box Ω F) (hg : c.Corrects p h B F G) (hh : h ≤ 1) (i : Fin 2)
    (hs : IsCompact S) (ho : S ⊆ Ω) (hc : Convex ℝ S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 h, ∀ x ∈ S, ∀ y ∈ S,
      ‖G t y i - G t x i‖ ≤ A / √t * ‖y - x‖ := by
  choose A hA ha using fun j => c.local_estimates (p.hd j) (hf j).1 (hg.source j) hh hs ho hc
  obtain ⟨L, hL, -⟩ := p.reaction_bounds
  have hA' : ∀ j, A j ≤ ‖A‖ := by
    intro j
    simpa [Real.norm_of_nonneg (hA j)] using norm_le_pi_norm A j
  refine ⟨(L + 1 : ℝ) * ‖A‖, by positivity, fun t ht x hx y hy => ?_⟩
  have hu : ‖c.state p F G t y - c.state p F G t x‖ ≤ ‖A‖ / √t * ‖y - x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    exact (ha j t ht x hx y hy).1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hA' j) (Real.sqrt_nonneg _)) (norm_nonneg _))
  have hr := (norm_le_pi_norm (p.reaction (c.state p F G t y) -
    p.reaction (c.state p F G t x)) i).trans
    ((hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hu L.coe_nonneg))
  have he := (ha i t ht x hx y hy).2.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hA' i) (Real.sqrt_nonneg _)) (norm_nonneg _))
  have heq : ∀ z ∈ S, G t z i = p.reaction (c.state p F G t z) i -
      layer Ω (c.error (p.d i)) (fun y => F y i) (fun s y => G s y i) t z := by
    intro z hz
    rw [hg.eqn t ht z (subset_closure (ho hz)),sub_sub]
    rfl
  rw [heq y hy, heq x hx, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add hr he).trans_eq ?_)
  ring

private lemma extended_increment {p : Model} {F : X → Fin 2 → ℝ} {G : ℝ → X → Fin 2 → ℝ}
    (hf : p.Box Ω F) (hg : c.Corrects p h B F G) (hh : h ≤ 1) (i : Fin 2) (hx : x ∈ Ω) :
    ∃ r > 0, closedBall x r ⊆ Ω ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioc 0 h, ∀ z ∈ closedBall x r, ∀ y,
      ‖Ω.indicator (fun b => G t b i) y - G t z i‖ ≤ L / √t * ‖z - y‖ := by
  obtain ⟨r,hr,ho⟩ := nhds_basis_closedBall.mem_iff.mp (c.isOpen.mem_nhds hx)
  obtain ⟨A,hA,ha⟩ := c.corrected_local hf hg hh i (isCompact_closedBall x r) ho
    (convex_closedBall _ _)
  have hB := (hg.source i).nonneg
  have hs : closedBall x (r / 2) ⊆ closedBall x r := closedBall_subset_closedBall (by linarith)
  refine ⟨r / 2, by positivity, hs.trans ho, max A (4 * B / r), by positivity, ?_⟩
  intro t ht z hz y
  have hz' := hs hz
  have ht' := ht.1
  by_cases hy : y ∈ closedBall x r
  · rw [indicator_of_mem (ho hy),norm_sub_rev (a := z)]
    exact (ha t ht z hz' y hy).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (norm_nonneg _))
  have hd : r / 2 ≤ ‖z - y‖ := by
    rw [← dist_eq_norm_sub, dist_comm]
    rw [mem_closedBall] at hz hy
    linarith [dist_triangle y z x]
  have h₁ : ‖Ω.indicator (fun b => G t b i) y‖ ≤ B / √t := by
    by_cases h : y ∈ Ω
    · rw [indicator_of_mem h]; exact (hg.source i).bound t ht y (subset_closure h)
    · rw [indicator_of_notMem h, norm_zero]; positivity
  refine (norm_sub_le _ _).trans ((add_le_add h₁
    ((hg.source i).bound t ht z (subset_closure (ho hz')))).trans ?_)
  calc
    _ = 4 * B / r / √t * (r / 2) := by field_simp; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For admissible initial data and a correction on a window of length at most one,
each component is `C¹` in space for each positive time in that window and its
derivative within the closed domain annihilates the normal at every frontier point. -/
theorem Corrects.boundary_regular {c : Collar Ω ρ} {p : Model} {F : X → Fin 2 → ℝ}
    {G : ℝ → X → Fin 2 → ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (i : Fin 2) :
    ContDiff ℝ 1 (fun x => c.state p F G t x i) ∧
      ∀ x ∈ frontier Ω,
        fderivWithin ℝ (fun y => c.state p F G t y i) (closure Ω) x (gradient ρ x) = 0 :=
  ⟨c.smooth_slice (p.hd i) (hf i).1 (hg.source i) hh ht,
    fun _ hx => c.neumann (p.hd i) (hf i).1 (hg.source i) hh ht hx⟩

section Second

-- Supply the canonical normed-group instance explicitly for the nested operator space.
local instance instHessianNorm : ContinuousENorm (X →L[ℝ] X →L[ℝ] ℝ) :=
  (SeminormedAddGroup.toESeminormedAddMonoid (E := X →L[ℝ] X →L[ℝ] ℝ)).toContinuousENorm

private lemma hessian_cancel {r : ℝ} (hr : 0 < r) :
    Integrable (D (D (heatKernel X r))) ∧ (∫ z, D (D (heatKernel X r)) z) = 0 := by
  let F := heatKernel X r
  have hf : ContDiff ℝ ∞ F := contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp
  have hd : ContDiff ℝ ∞ (D F) := hf.fderiv_right (by simp)
  have hd' := hd.continuous_fderiv (by simp)
  obtain ⟨A,hA,ha⟩ := gaussian_loss (n := n) hr
  have hb := ha 1 ⟨zero_lt_one,le_rfl⟩
  simp only [mul_one, Real.sqrt_one, div_one] at hb
  have hi := (integrable_heatKernel (E := X) (mul_pos zero_lt_two hr)).const_mul A
  have h₁ : Integrable (D F) := by
    refine hi.mono' hd.continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _))
      (by positivity)) (hb z)
  have h₂ : Integrable (D (D F)) := by
    have hin := hd'.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : X) 1)
    have hout : IntegrableOn (D (D F)) (closedBall (0 : X) 1)ᶜ := by
      refine hi.integrableOn.mono' hd'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
      have hn : 1 ≤ ‖z‖ := (show 1 < ‖z‖ by simpa [mem_closedBall] using hz).le
      refine (le_mul_of_one_le_left (norm_nonneg _) hn).trans ?_
      exact (le_add_of_nonneg_left (by positivity)).trans (hb z)
    simpa using hin.union hout
  refine ⟨h₂, ContinuousLinearMap.ext fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply h₂,zero_apply]
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : X => (1 : ℝ)) (g := D F) (v := v) (by simp)
    (by simpa using h₂.apply_continuousLinearMap v) (by simpa using h₁)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hd.differentiable (by simp) _)
  simpa only [one_smul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, integral_zero,
    neg_zero] using he

include c in
private lemma hessian_direct (hd : 0 < d) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X, ∀ {M : ℝ} {f : X → ℝ}, Data Ω M f → ∀ L : ℝ, 0 ≤ L →
      (∀ y, ‖Ω.indicator f y - f x‖ ≤ L * ‖x - y‖) →
      ‖act Ω (dx (dx (direct d))) f t x‖ ≤ A / √t * L := by
  obtain ⟨A,hA,ha⟩ := gaussian_loss (n := n) hd
  refine ⟨A,hA.le,fun t ht x M f hf L hL hinc => ?_⟩
  let H := D (D (heatKernel X (d * t)))
  have hh := mul_pos hd ht.1
  obtain ⟨hi,he⟩ := hessian_cancel (n := n) hh
  have hk : Regular (direct (n := n) d) := fun _ h => smooth_direct hd h
  have hid : dx (dx (direct d)) t x = fun y => H (x - y) := by
    funext y
    simp only [dx,direct,fderiv_comp_sub,H]
  have h₁ := c.integrable hk.spatial.spatial hf ht.1 x
  rw [hid] at h₁
  have aux : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (J : X → Y), Integrable J → (∫ z, J z) = 0 →
      IntegrableOn (fun y => f y • J (x - y)) Ω →
      (∫ y in Ω, f y • J (x - y)) = ∫ y, (Ω.indicator f y - f x) • J (x - y) := by
    intro Y _ _ J hJ he hI
    have hj : Integrable (fun y => f x • J (x - y)) := (hJ.comp_sub_left x).smul (f x)
    have hz : (∫ y, f x • J (x - y)) = 0 := by
      rw [integral_smul, integral_sub_left_eq_self J volume x, he,smul_zero]
    rw [← integral_indicator c.isOpen.measurableSet, ← sub_zero
      (∫ y, Ω.indicator (fun y => f y • J (x - y)) y), ← hz,
      ← integral_sub (hI.integrable_indicator c.isOpen.measurableSet) hj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω <;> simp [hy,sub_smul]
  unfold act
  rw [hid, aux H hi he h₁]
  have h₂t := mul_pos zero_lt_two hh
  refine (norm_integral_le_of_norm_le (((integrable_heatKernel h₂t).comp_sub_left x).const_mul
    (A / √t * L)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun y => ?_
    have hb : ‖x - y‖ * ‖H (x - y)‖ ≤ A / √t * heatKernel X (2 * (d * t)) (x - y) :=
      (le_add_of_nonneg_left (by positivity)).trans (ha t ht (x - y))
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (hinc y) (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (A / √t) L, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hL
  · rw [integral_const_mul, integral_sub_left_eq_self (heatKernel X _) volume x,
      integral_heatKernel h₂t, mul_one]

private lemma hessian_image (hd : 0 < d) (hs : IsCompact S) (ho : S ⊆ Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ {M : ℝ} {f : X → ℝ}, Data Ω M f →
      ‖act Ω (dx (dx (c.mirror d))) f t x‖ ≤ A * M := by
  have hc : ContinuousOn (fun p : ℝ × X × X => dx (dx (c.mirror d)) p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ S ×ˢ closure Ω) := by
    intro p hp
    have hm := (c.smooth_mirror (t := p.1) hd (Or.inr ⟨ho hp.2.1, hp.2.2⟩)).dx.dx
    exact (ContDiffAt.continuousAt hm).continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (hs.prod c.compact)).exists_bound_of_continuousOn hc
  refine ⟨volume.real Ω * |A|, by positivity, fun t ht x hx M f hf => ?_⟩
  refine (c.act_le hf (integrableOn_const (C := |A|) c.finite) fun y hy =>
    (hA (t,x,y) ⟨Ioc_subset_Icc_self ht,hx,subset_closure hy⟩).trans (le_abs_self _)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

private lemma hessian_split (hd : 0 < d) (ht : 0 < t) (x : X) (hf : Data Ω M f) :
    act Ω (dx (dx (c.kernel d))) f t x = act Ω (dx (dx (direct d))) f t x +
      act Ω (dx (dx (c.mirror d))) f t x := by
  have hd' : Regular (direct (n := n) d) := fun _ h => smooth_direct hd h
  have hm : Regular (c.mirror d) := fun _ h _ _ => c.smooth_mirror hd (Or.inl h)
  unfold act
  rw [← integral_add (c.integrable hd'.spatial.spatial hf ht x)
    (c.integrable hm.spatial.spatial hf ht x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : (fun z => dx (c.kernel d) t z y) = fun z =>
      dx (direct d) t z y + dx (c.mirror d) t z y := by
    funext z
    exact (((hd' ht z y).space.differentiableAt (by simp)).hasFDerivAt.fun_add
      ((hm ht z y).space.differentiableAt (by simp)).hasFDerivAt).fderiv
  dsimp only
  rw [← smul_add]
  change f y • D (fun z => dx (c.kernel d) t z y) x = _
  rw [h, (((hd'.spatial ht x y).space.differentiableAt (by simp)).hasFDerivAt.fun_add
    ((hm.spatial ht x y).space.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

private lemma local_hessian {p : Model} {F : X → Fin 2 → ℝ} {G : ℝ → X → Fin 2 → ℝ}
    (hf : p.Box Ω F) (hg : c.Corrects p h B F G) (hh : h ≤ 1) (i : Fin 2) (hx : x ∈ Ω) :
    ∃ U ∈ 𝓝 x, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc 0 h, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ U,
      ‖act Ω (dx (dx (c.kernel (p.d i)))) (fun y => G s y i) r z‖ ≤ A / √s / √r := by
  obtain ⟨a,ha,ho,L,hL,hl⟩ := c.extended_increment hf hg hh i hx
  obtain ⟨A,hA,h₁⟩ := c.hessian_direct (p.hd i)
  obtain ⟨Q,hQ,h₂⟩ := c.hessian_image (p.hd i) (isCompact_closedBall x a) ho
  have hB := (hg.source i).nonneg
  refine ⟨closedBall x a, closedBall_mem_nhds x ha,A * L + Q * B,by positivity,?_⟩
  intro s hs r hr z hz
  have hdata := (hg.source i).data c.isOpen hs
  rw [c.hessian_split (p.hd i) hr.1 z hdata]
  refine (norm_add_le _ _).trans ((add_le_add
    (h₁ r hr z hdata _ (by positivity) (hl s hs z hz)) (h₂ r hr z hz hdata)).trans ?_)
  have hr' := hr.1
  have hle := Real.sqrt_le_one.mpr hr.2
  have hs' := hs.1
  field_simp
  linarith [mul_le_of_le_one_right (mul_nonneg hQ hB) hle]

section Interior

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → V}

private def Controlled (Ω : Set X) (h : ℝ) (g : ℝ → X → ℝ) (K : ℝ → X → X → V) :=
  ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ioc 0 h, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ U,
    ‖act Ω K (g s) r z‖ ≤ A / √s / √r

include c

private lemma lag_cont (hk : Regular K) (hg : Source Ω h B g) {s : ℝ} (hs : s ∈ Ioc 0 h)
    {r : ℝ} (hr : 0 < r) (x : X) :
    ContinuousWithinAt (fun p : ℝ × ℝ × X => act Ω K (g p.1) p.2.1 p.2.2)
      (Ioc 0 h ×ˢ Ioi 0 ×ˢ univ) (s,r,x) := by
  let T := Ioc 0 h ×ˢ Ioi (0 : ℝ) ×ˢ (univ : Set X)
  let q := (s,r,x)
  have hs0 := hs.1
  refine c.tendsto_act (l := 𝓝[T] q) (u := fun p => p.2.1) (z := fun p => p.2.2)
    (F := fun p => g p.1) (f := g s) (M := B / √(s / 2)) hk hr
    (continuous_fst.comp continuous_snd).continuousWithinAt
    (continuous_snd.comp continuous_snd).continuousWithinAt ?_ ?_
  · have he : ∀ᶠ p in 𝓝[T] q, s / 2 < p.1 :=
      continuous_fst.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by dsimp [q]; linarith))
    filter_upwards [he, self_mem_nhdsWithin] with p hp hp'
    have hd := hg.data c.isOpen hp'.1
    exact ⟨div_nonneg hg.nonneg (Real.sqrt_nonneg _),hd.meas,fun y hy => (hd.bound _ hy).trans
      (div_le_div_of_nonneg_left hg.nonneg (by positivity) (Real.sqrt_le_sqrt hp.le))⟩
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
    have h : Tendsto (fun p => (p.1,y)) (𝓝[T] q) (𝓝[Ioc 0 h ×ˢ closure Ω] (s,y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt.tendsto.prodMk_nhds
        tendsto_const_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with p hp using ⟨hp.1,subset_closure hy⟩
    exact (hg.cont (s,y) ⟨hs,subset_closure hy⟩).tendsto.comp h

private lemma controlled_integrable (hk : Regular K) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g K) (ht : t ∈ Ioc 0 h) (hx : x ∈ Ω) :
    IntegrableOn (fun s => act Ω K (g s) (t - s) x) (Ioo 0 t) := by
  obtain ⟨U,hu,A,_,ha⟩ := hb x hx
  refine ((weight_integral ht.1).1.const_mul A).mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    have hc : ContinuousOn (fun p : ℝ × ℝ × X => act Ω K (g p.1) p.2.1 p.2.2)
        (Ioc 0 h ×ˢ Ioi 0 ×ˢ univ) := fun p hp => c.lag_cont hk hg hp.1 hp.2.1 _
    exact hc.comp (f := fun s => (s,t - s,x)) (by fun_prop) (fun s hs =>
      ⟨⟨hs.1,hs.2.le.trans ht.2⟩,sub_pos.mpr hs.2,mem_univ _⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine (ha s ⟨hs.1,hs.2.le.trans ht.2⟩ _
      ⟨sub_pos.mpr hs.2,(sub_le_self _ hs.1.le).trans (ht.2.trans hh)⟩ x
      (mem_of_mem_nhds hu)).trans_eq ?_
    unfold weight
    ring

private lemma controlled_cont (hk : Regular K) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g K) : ContinuousOn (Function.uncurry (past Ω K g)) (Ioc 0 h ×ˢ Ω) := by
  let F := fun (p : ℝ × X) (a : ℝ) => p.1 • act Ω K (g (p.1 * a)) (p.1 - p.1 * a) p.2
  let T := Ioc 0 h ×ˢ Ω
  have hsc : ∀ p ∈ T, Function.uncurry (past Ω K g) p = ∫ a in Ioo (0 : ℝ) 1, F p a := by
    intro p hp
    unfold Function.uncurry past F
    rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hp.1.1.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.smul_integral_comp_mul_left (fun s => act Ω K (g s) (p.1 - s) p.2),
      mul_zero,mul_one]
  have hp' : ∀ p ∈ T, ∀ a ∈ Ioo (0 : ℝ) 1, p.1 * a ∈ Ioo 0 p.1 := fun p hp a ha =>
    ⟨mul_pos hp.1.1 ha.1,mul_lt_of_lt_one_right hp.1.1 ha.2⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ × X => act Ω K (g p.1) p.2.1 p.2.2)
      (Ioc 0 h ×ˢ Ioi 0 ×ˢ univ) := fun p hp => c.lag_cont hk hg hp.1 hp.2.1 _
  have hc' : ContinuousOn (Function.uncurry F) (T ×ˢ Ioo (0 : ℝ) 1) := by
    refine (continuous_fst.fst.continuousOn).smul (hc.comp (f := fun p : (ℝ × X) × ℝ =>
      (p.1.1 * p.2,p.1.1 - p.1.1 * p.2,p.1.2)) (by fun_prop) ?_)
    intro p hp
    have ha := hp' p.1 hp.1 p.2 hp.2
    exact ⟨⟨ha.1,ha.2.le.trans hp.1.1.2⟩,sub_pos.mpr ha.2,mem_univ _⟩
  refine ContinuousOn.congr (f := fun p => ∫ a in Ioo (0 : ℝ) 1, F p a) ?_ hsc
  intro p hp
  obtain ⟨U,hu,A,_,ha⟩ := hb p.2 hp.2
  refine tendsto_integral_filter_of_dominated_convergence (fun a => A * weight 1 a) ?_ ?_
    ((weight_integral zero_lt_one).1.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using
      (hc'.uncurry_left q hq).aestronglyMeasurable measurableSet_Ioo
  · have hu' : ∀ᶠ q in 𝓝[T] p, q.2 ∈ U := continuous_snd.continuousWithinAt.tendsto hu
    filter_upwards [self_mem_nhdsWithin,hu'] with q hq hqu
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a hac
    have hs := hp' q hq a hac
    have hq' := hq.1.1
    unfold F
    rw [norm_smul,Real.norm_of_nonneg hq'.le]
    refine (mul_le_mul_of_nonneg_left (ha _ ⟨hs.1,hs.2.le.trans hq.1.2⟩ _
      ⟨sub_pos.mpr hs.2,(sub_le_self _ hs.1.le).trans (hq.1.2.trans hh)⟩ q.2 hqu)
        hq'.le).trans_eq ?_
    have h₁ := hac.1
    have h₂ := sub_pos.mpr hac.2
    unfold weight
    rw [show q.1 - q.1 * a = q.1 * (1 - a) by ring,Real.sqrt_mul hq'.le,Real.sqrt_mul hq'.le]
    field_simp
    rw [Real.sq_sqrt hq'.le]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha'
    exact hc'.uncurry_right a ha' p hp

private lemma control_space (hk : Estimate Ω S K C) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g (dx K)) (ht : t ∈ Ioc 0 h) (hx : x ∈ Ω) (hs : S ∈ 𝓝 x) :
    HasFDerivAt (past Ω K g t) (past Ω (dx K) g t x) x := by
  obtain ⟨U,hu,A,_,ha⟩ := hb x hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w s => act Ω K (g s) (t - s) w)
    (F' := fun w s => act Ω (dx K) (g s) (t - s) w) (bound := fun s => A * weight t s)
    hu ?_ (c.past_integrable hk hg hh ht (mem_of_mem_nhds hs))
    (c.controlled_integrable hk.reg.spatial hg hh hb ht hx).aestronglyMeasurable ?_
    ((weight_integral ht.1).1.const_mul _) ?_
  · filter_upwards [hs] with w hw using (c.past_integrable hk hg hh ht hw).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hss w hw
    refine (ha s ⟨hss.1,hss.2.le.trans ht.2⟩ _
      ⟨sub_pos.mpr hss.2,(sub_le_self _ hss.1.le).trans (ht.2.trans hh)⟩ w hw).trans_eq ?_
    unfold weight
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hss w _ using
      c.act_space hk.reg (hg.data c.isOpen ⟨hss.1,hss.2.le.trans ht.2⟩) (sub_pos.mpr hss.2) w

end Interior

private lemma second_space (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g (dx (dx (c.kernel d)))) (ht : t ∈ Ioc 0 h) (hx : x ∈ Ω) :
    HasFDerivAt (D (layer Ω (c.kernel d) f g t))
      (layer Ω (dx (dx (c.kernel d))) f g t x) x := by
  have he : D (layer Ω (c.kernel d) f g t) = layer Ω (dx (c.kernel d)) f g t :=
    funext fun y => (c.spatial hd hf hg hh ht y).fderiv
  rw [he]
  obtain ⟨_,ha⟩ := c.estimate_grad hd (isCompact_closedBall x 1)
  exact (c.act_space ha.reg hf ht.1 x).fun_add
    (c.control_space ha hg hh hb ht hx (closedBall_mem_nhds x zero_lt_one))

private lemma hessian_cont (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g (dx (dx (c.kernel d)))) :
    ContinuousOn (fun p : ℝ × X => D (D (layer Ω (c.kernel d) f g p.1)) p.2) (Ioc 0 h ×ˢ Ω) := by
  have hr := (c.estimate_kernel hd Ω).reg.spatial.spatial
  exact ((c.act_cont hr hf Ioc_subset_Ioi_self Ω).add
    (c.controlled_cont hr hg hh hb)).congr fun p hp =>
      (c.second_space hd hf hg hh hb hp.1 hp.2).fderiv

/-- For admissible data and a correction on a window of length at most one, both state
components are `C²` in the interior at every positive time in the window. -/
theorem Corrects.interior_slice {c : Collar Ω ρ} {p : Model} {F : X → Fin 2 → ℝ}
    {G : ℝ → X → Fin 2 → ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (i : Fin 2) : ContDiffOn ℝ 2 (fun x => c.state p F G t x i) Ω := by
  have hb : Controlled Ω h (fun s y => G s y i) (dx (dx (c.kernel (p.d i)))) :=
    fun _ hx => c.local_hessian hf hg hh i hx
  let u := layer Ω (c.kernel (p.d i)) (fun y => F y i) (fun s y => G s y i)
  change ContDiffOn ℝ 2 (u t) Ω
  have h₁ : ContDiff ℝ 1 (u t) := c.smooth_slice (p.hd i) (hf i).1 (hg.source i) hh ht
  have h₂ : ContinuousOn (D (D (u t))) Ω := by
    have he : ContinuousOn (Function.uncurry (fun t => D (D (u t)))) (Ioc 0 h ×ˢ Ω) :=
      c.hessian_cont (p.hd i) (hf i).1 (hg.source i) hh hb
    exact he.uncurry_left t ht
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen c.isOpen]
  refine ⟨(h₁.differentiable one_ne_zero).differentiableOn, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen c.isOpen]
  exact ⟨fun x hx => (c.second_space (p.hd i) (hf i).1 (hg.source i) hh hb ht hx).differentiableAt
    |>.differentiableWithinAt, by simp, contDiffOn_zero.mpr h₂⟩

private def traceForm : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
    (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) (e i))

private lemma trace_lap (f : X → ℝ) (x : X) : Δ f x = traceForm (n := n) (D (D f) x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [traceForm, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private def rate (d t : ℝ) (x y : X) := deriv (fun r => c.kernel d r x y) t

private lemma rate_eq (hd : 0 < d) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    act Ω (c.rate d) f t x = d * traceForm (n := n) (act Ω (dx (dx (c.kernel d))) f t x) +
      act Ω (c.error d) f t x := by
  have hk := (c.estimate_kernel hd Ω).reg
  have he := (c.act_time hk hf ht x).unique (c.act_equation hd hf ht x)
  rw [trace_lap, show D (act Ω (c.kernel d) f t) = act Ω (dx (c.kernel d)) f t from
    funext fun z => (c.act_space hk hf ht z).fderiv, (c.act_space hk.spatial hf ht x).fderiv] at he
  exact he

private lemma control_rate (hd : 0 < d) (hg : Source Ω h B g)
    (hb : Controlled Ω h g (dx (dx (c.kernel d)))) : Controlled Ω h g (c.rate d) := by
  intro x hx
  obtain ⟨U,hu,A,hA,ha⟩ := hb x hx
  obtain ⟨C,hC,he⟩ := c.act_error_le hd
  have hB := hg.nonneg
  let T := traceForm (n := n)
  have bound : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →L[ℝ] ℝ),
      ∃ Q : ℝ, 0 < Q ∧ ∀ v, ‖l v‖ ≤ Q * ‖v‖ := by
    intro V _ _ l
    exact l.bound
  obtain ⟨Q,hQ,hT⟩ := bound (V := X →L[ℝ] X →L[ℝ] ℝ) T
  refine ⟨U ∩ Ω, inter_mem hu (c.isOpen.mem_nhds hx),d * Q * A + C * B,by positivity,?_⟩
  intro s hs r hr z hz
  have hdata := hg.data c.isOpen hs
  rw [c.rate_eq hd hdata hr.1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Real.norm_of_nonneg hd.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((hT _).trans
    (mul_le_mul_of_nonneg_left (ha s hs r hr z hz.1) hQ.le)) hd.le)
    (he r hr z (subset_closure hz.2) hdata)).trans_eq (by ring)

private lemma rate_equation (hd : 0 < d) (hf : Data Ω M f) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hb : Controlled Ω h g (dx (dx (c.kernel d)))) (ht : t ∈ Ioc 0 h) (hx : x ∈ Ω) :
    layer Ω (c.rate d) f g t x = d * Δ (layer Ω (c.kernel d) f g t) x +
      layer Ω (c.error d) f g t x := by
  have hk := (c.estimate_kernel hd Ω).reg
  have hi := c.controlled_integrable hk.spatial.spatial hg hh hb ht hx
  obtain ⟨E,he⟩ := c.estimate_error hd
  have hj := c.past_integrable he hg hh ht (subset_closure hx)
  let T := traceForm (n := n)
  have hq : past Ω (c.rate d) g t x = d * T (past Ω (dx (dx (c.kernel d))) g t x) +
      past Ω (c.error d) g t x := by
    unfold past
    rw [← T.integral_comp_comm hi, ← integral_const_mul,
      ← integral_add ((T.integrable_comp hi).const_mul d) hj]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    exact c.rate_eq hd (hg.data c.isOpen ⟨hs.1,hs.2.le.trans ht.2⟩) (sub_pos.mpr hs.2) x
  rw [trace_lap, (c.second_space hd hf hg hh hb ht hx).fderiv]
  unfold layer
  rw [c.rate_eq hd hf ht.1, hq, map_add]
  unfold T
  ring

-- For a < b, truncate both integrals at a. The slope is the sum of this
-- truncated difference quotient and the average over the remaining interval.
private def lag (d : ℝ) (g : ℝ → X → ℝ) (x : X) (r s : ℝ) :=
  act Ω (c.kernel d) (g s) (r - s) x

private def bulk (d : ℝ) (g : ℝ → X → ℝ) (x : X) (a b r : ℝ) :=
  a * ((c.lag d g x b (a * r) - c.lag d g x a (a * r)) / (b - a))

private def edge (d : ℝ) (g : ℝ → X → ℝ) (x : X) (a b r : ℝ) :=
  c.lag d g x b (a + (b - a) * r)

private lemma split_slope (hd : 0 < d) (hg : Source Ω h B g) (hh : h ≤ 1) (x : X)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ h) :
    slope (fun t => past Ω (c.kernel d) g t x) a b =
      (∫ r in Ioo (0 : ℝ) 1, c.bulk d g x a b r) + ∫ r in Ioo (0 : ℝ) 1, c.edge d g x a b r := by
  let F := c.lag d g x
  have hI : ∀ u ∈ Ioc 0 h, IntegrableOn (F u) (Ioo 0 u) := fun _ hu =>
    c.past_integrable (c.estimate_kernel hd univ) hg hh hu (mem_univ x)
  have hbi := hI b ⟨ha.trans hab,hb⟩
  have h₁ : IntervalIntegrable (F b) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr
      (hbi.mono_set (Ioo_subset_Ioo_right hab.le))
  have h₂ : IntervalIntegrable (F b) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (hbi.mono_set (Ioo_subset_Ioo_left ha.le))
  have h₃ := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr (hI a ⟨ha,hab.le.trans hb⟩)
  have hP : ∀ u, 0 < u → past Ω (c.kernel d) g u x = ∫ s in (0 : ℝ)..u, F u s := by
    intro u hu
    rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
    rfl
  have hB : (∫ r in Ioo (0 : ℝ) 1, c.bulk d g x a b r) =
      ((∫ s in (0 : ℝ)..a, F b s) - ∫ s in (0 : ℝ)..a, F a s) / (b - a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    unfold bulk
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (fun s => (F b s - F a s) / (b - a)),
      mul_zero, mul_one, intervalIntegral.integral_div, intervalIntegral.integral_sub h₁ h₃]
  have hE : (∫ r in Ioo (0 : ℝ) 1, c.edge d g x a b r) = (∫ s in a..b, F b s) / (b - a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    unfold edge
    rw [intervalIntegral.integral_comp_mul_left (fun s => F b (a + s)) (sub_ne_zero.mpr hab.ne'),
      mul_zero, mul_one, intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
      smul_eq_mul, div_eq_inv_mul]
  rw [slope_def_field, hP a ha, hP b (ha.trans hab),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hB, hE]
  ring

private lemma lag_mid (hd : 0 < d) (hg : Source Ω h B g) (x : X) {a b r : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ h) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ v ∈ Ioo a b, c.bulk d g x a b r = a * act Ω (c.rate d) (g (a * r)) (v - a * r) x := by
  have har := mul_lt_of_lt_one_right ha hr.2
  have hs := hg.data c.isOpen (t := a * r) ⟨mul_pos ha hr.1,har.le.trans (hab.le.trans hb)⟩
  have hd' : ∀ v ∈ Icc a b, HasDerivAt (fun u => c.lag d g x u (a * r))
      (act Ω (c.rate d) (g (a * r)) (v - a * r) x) v := by
    intro v hv
    have h := c.act_time (c.estimate_kernel hd Ω).reg hs (sub_pos.mpr (har.trans_le hv.1)) x
    exact (h.comp v ((hasDerivAt_id' v).sub_const (a * r))).congr_deriv (mul_one _)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope _ _ hab
    (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd' u (Ioo_subset_Icc_self hu))
  exact ⟨v,hv,congrArg (a * ·) he.symm⟩

private lemma lag_continuous (hd : 0 < d) (hg : Source Ω h B g) (x : X)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ h) :
    ContinuousOn (c.bulk d g x a b) (Ioo (0 : ℝ) 1) ∧
      ContinuousOn (c.edge d g x a b) (Ioo (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ × X => act Ω (c.kernel d) (g p.1) p.2.1 p.2.2)
      (Ioc 0 h ×ˢ Ioi 0 ×ˢ univ) := fun p hp =>
    c.lag_cont (c.estimate_kernel hd Ω).reg hg hp.1 hp.2.1 _
  have h₁ : ∀ u ∈ Icc a b, ContinuousOn (fun r => c.lag d g x u (a * r)) (Ioo 0 1) := by
    intro u hu
    refine hc.comp (f := fun r => (a * r,u - a * r,x)) (by fun_prop) ?_
    intro r hr
    have h := (mul_lt_of_lt_one_right ha hr.2).trans_le hu.1
    exact ⟨⟨mul_pos ha hr.1,h.le.trans (hu.2.trans hb)⟩,sub_pos.mpr h,mem_univ _⟩
  refine ⟨continuousOn_const.mul (((h₁ b (right_mem_Icc.mpr hab.le)).sub
    (h₁ a (left_mem_Icc.mpr hab.le))).div_const _),?_⟩
  refine hc.comp (f := fun r => (a + (b - a) * r,b - (a + (b - a) * r),x)) (by fun_prop) ?_
  intro r hr
  have h₀ := mul_pos (sub_pos.mpr hab) hr.1
  have h₁ := mul_lt_of_lt_one_right (sub_pos.mpr hab) hr.2
  exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,show 0 < b - (a + (b - a) * r) by linarith,
    mem_univ _⟩

private lemma bulk_limit (hd : 0 < d) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hc : Controlled Ω h g (c.rate d)) (ht : t ∈ Ioc 0 h) (hx : x ∈ Ω)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 t))
    (he : ∀ j, 0 < a j ∧ a j < b j ∧ b j ≤ h) :
    Tendsto (fun j => ∫ r in Ioo (0 : ℝ) 1, c.bulk d g x (a j) (b j) r) atTop
      (𝓝 (past Ω (c.rate d) g t x)) := by
  obtain ⟨U,hU,A,hA,hbound⟩ := hc x hx
  have hlim : past Ω (c.rate d) g t x = ∫ r in Ioo (0 : ℝ) 1,
      t * act Ω (c.rate d) (g (t * r)) (t - t * r) x := by
    unfold past
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (fun s => act Ω (c.rate d) (g s) (t - s) x),
      mul_zero,mul_one]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun r => A * weight 1 r) ?_
    ((weight_integral zero_lt_one).1.const_mul _) ?_ ?_
  · intro j
    obtain ⟨h₁,h₂,h₃⟩ := he j
    exact (c.lag_continuous hd hg x h₁ h₂ h₃).1.aestronglyMeasurable measurableSet_Ioo
  · intro j
    obtain ⟨h₁,h₂,h₃⟩ := he j
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    obtain ⟨v,hv,hv'⟩ := c.lag_mid hd hg x h₁ h₂ h₃ hr
    have hp := mul_pos h₁ hr.1
    have hl := mul_lt_of_lt_one_right h₁ hr.2
    have hb' := sub_pos.mpr (hl.trans hv.1)
    rw [hv',norm_mul,Real.norm_of_nonneg h₁.le]
    have hq := hbound _ ⟨hp,hl.le.trans (h₂.le.trans h₃)⟩ _
      ⟨hb',(sub_le_self v hp.le).trans (hv.2.le.trans (h₃.trans hh))⟩ x (mem_of_mem_nhds hU)
    refine (mul_le_mul_of_nonneg_left hq h₁.le).trans ?_
    calc
      _ ≤ a j * (A / √(a j * r) / √(a j - a j * r)) := by
        have := sub_pos.mpr hl
        gcongr
        exact hv.1.le
      _ = _ := by
        have hr' := hr.1
        have hr'' := sub_pos.mpr hr.2
        unfold weight
        rw [show a j - a j * r = a j * (1 - r) by ring,Real.sqrt_mul h₁.le,Real.sqrt_mul h₁.le]
        field_simp
        rw [Real.sq_sqrt h₁.le]
        ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    choose v hv heq using fun j => c.lag_mid hd hg x (he j).1 (he j).2.1 (he j).2.2 hr
    have hv' := ha.squeeze hb (f := v) (fun j => (hv j).1.le) (fun j => (hv j).2.le)
    have htr := mul_lt_of_lt_one_right ht.1 hr.2
    have hs := ha.mul_const r
    have hrate : Regular (c.rate d) := (c.estimate_kernel hd Ω).reg.temporal
    have hc' := c.lag_cont hrate hg (s := t * r)
      ⟨mul_pos ht.1 hr.1,htr.le.trans ht.2⟩ (sub_pos.mpr htr) x
    have hp : Tendsto (fun j => (a j * r,v j - a j * r,x)) atTop
        (𝓝[Ioc 0 h ×ˢ Ioi 0 ×ˢ univ] (t * r,t - t * r,x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hs.prodMk_nhds ((hv'.sub hs).prodMk_nhds
        tendsto_const_nhds),Eventually.of_forall fun j => ?_⟩
      have h₁ := mul_lt_of_lt_one_right (he j).1 hr.2
      exact ⟨⟨mul_pos (he j).1 hr.1,h₁.le.trans ((he j).2.1.le.trans (he j).2.2)⟩,
        sub_pos.mpr (h₁.trans (hv j).1),mem_univ _⟩
    exact (ha.mul (hc'.tendsto.comp hp)).congr' (Eventually.of_forall fun j => (heq j).symm)

/-- For positive diffusivity, as positive times vanish and observation points converge
in the closure, the sum kernel applied to individually bounded measurable data tending
uniformly on `Ω` to a function continuous on the closure recovers its value at the limit. -/
theorem initial_vary {F : ℕ → X → ℝ} {u : ℕ → X} {τ : ℕ → ℝ} (hd : 0 < d)
    (hx : x ∈ closure Ω) (hu : Tendsto u atTop (𝓝 x)) (hΩ : ∀ i, u i ∈ closure Ω)
    (ht : Tendsto τ atTop (𝓝 0)) (hp : ∀ i, 0 < τ i) (hf : ContinuousOn f (closure Ω))
    (hm : ∀ i, ∃ M, Data Ω M (F i)) (hv : TendstoUniformlyOn F f atTop Ω) :
    Tendsto (fun i => act Ω (c.kernel d) (F i) (τ i) (u i)) atTop (𝓝 (f x)) := by
  obtain ⟨M,hM⟩ := c.data_of_continuous hf
  have hi := c.initial hd hx hu hΩ ht hp hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hi (ε / 3) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hv (ε / 3) (by positivity)] with i hi' hv'
  obtain ⟨B,hB⟩ := hm i
  have he : Data Ω (ε / 3) (F i - f) := by
    refine ⟨by positivity,hB.meas.sub hM.meas,fun y hy => ?_⟩
    simpa only [dist_eq_norm_sub,norm_sub_rev (f y),Pi.sub_apply] using (hv' y hy).le
  refine (dist_triangle _ (act Ω (c.kernel d) f (τ i) (u i)) _).trans_lt
    ((add_lt_add_of_le_of_lt (b := 2 * (ε / 3)) ?_ hi').trans_eq (by ring))
  rw [dist_eq_norm_sub,c.act_sub (c.estimate_kernel hd Ω).reg hB hM (hp i)]
  exact c.act_kernel_le hd he (hp i) _

private lemma edge_limit (hd : 0 < d) (hg : Source Ω h B g) (ht : t ∈ Ioc 0 h)
    (hx : x ∈ Ω) {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 t))
    (he : ∀ j, 0 < a j ∧ a j < b j ∧ b j ≤ h) :
    Tendsto (fun j => ∫ r in Ioo (0 : ℝ) 1, c.edge d g x (a j) (b j) r) atTop (𝓝 (g t x)) := by
  have ht' := ht.1
  let s := fun j r => a j + (b j - a j) * r
  have hs : ∀ j, ∀ r ∈ Ioo (0 : ℝ) 1, s j r ∈ Ioo (a j) (b j) := by
    intro j r hr
    have h₀ := sub_pos.mpr (he j).2.1
    unfold s
    exact ⟨lt_add_of_pos_right _ (mul_pos h₀ hr.1),by
      linarith [mul_lt_of_lt_one_right h₀ hr.2]⟩
  have hs' : ∀ j, ∀ r ∈ Ioo (0 : ℝ) 1, s j r ∈ Ioc 0 h := fun j r hr =>
    ⟨(he j).1.trans (hs j r hr).1, (hs j r hr).2.le.trans (he j).2.2⟩
  have heq : (∫ _ in Ioo (0 : ℝ) 1, g t x) = g t x := by
    simp [Real.volume_real_Ioo]
  conv_rhs => rw [← heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (B / √(t / 2)))
    ?_ ?_ (integrableOn_const (by simp [Real.volume_Ioo])) ?_
  · exact Eventually.of_forall fun j => (c.lag_continuous hd hg x (he j).1 (he j).2.1
      (he j).2.2).2.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ha.eventually (lt_mem_nhds (show t / 2 < t by linarith))] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine (c.act_kernel_le hd (hg.data c.isOpen (hs' j r hr))
      (sub_pos.mpr (hs j r hr).2) x).trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hg.nonneg (by positivity)
      (Real.sqrt_le_sqrt (hj.trans (hs j r hr).1).le)) zero_le_two
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hv : Tendsto (fun j => s j r) atTop (𝓝 t) :=
      ha.squeeze hb (fun j => (hs j r hr).1.le) (fun j => (hs j r hr).2.le)
    have hτ : Tendsto (fun j => b j - s j r) atTop (𝓝 0) := by simpa using hb.sub hv
    refine c.initial_vary (F := fun j => g (s j r)) (u := fun _ => x) hd (subset_closure hx)
      tendsto_const_nhds (fun _ => subset_closure hx) hτ (fun j => sub_pos.mpr (hs j r hr).2)
      (hg.cont.uncurry_left _ ht) (fun j => ⟨_,hg.data c.isOpen (hs' j r hr)⟩) ?_
    let T := Icc (t / 2) h
    have hT : T ⊆ Ioc 0 h := fun _ h => ⟨lt_of_lt_of_le (by positivity) h.1,h.2⟩
    have hU := (isCompact_Icc.prod c.compact).uniformContinuousOn_of_continuous
      (hg.cont.mono (prod_mono_left hT))
    have he' : Tendsto (fun j => s j r) atTop (𝓝[T] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hv,?_⟩
      filter_upwards [hv.eventually (lt_mem_nhds (show t / 2 < t by linarith))] with j hj using
        ⟨hj.le,(hs' j r hr).2⟩
    have hw := hU.tendstoUniformlyOn (x := t) ⟨by linarith,ht.2⟩
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (he'.eventually (Metric.tendstoUniformlyOn_iff.mp hw ε hε)).mono fun j hj y hy =>
        hj y (subset_closure hy)

private lemma time_past (hd : 0 < d) (hg : Source Ω h B g) (hh : h ≤ 1)
    (hc : Controlled Ω h g (c.rate d)) (ht : t ∈ Ioo 0 h) (hx : x ∈ Ω) :
    HasDerivAt (fun r => past Ω (c.kernel d) g r x) (past Ω (c.rate d) g t x + g t x) t := by
  have lim : ∀ {a b : ℕ → ℝ}, Tendsto a atTop (𝓝 t) → Tendsto b atTop (𝓝 t) →
      (∀ᶠ j in atTop, 0 < a j ∧ a j < b j ∧ b j ≤ h) →
      Tendsto (fun j => slope (fun r => past Ω (c.kernel d) g r x) (a j) (b j)) atTop
        (𝓝 (past Ω (c.rate d) g t x + g t x)) := by
    intro a b ha hb he
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    rw [← tendsto_add_atTop_iff_nat N]
    have ha' := ha.comp (tendsto_add_atTop_nat N)
    have hb' := hb.comp (tendsto_add_atTop_nat N)
    have he' := fun j => hN _ (Nat.le_add_left N j)
    have h₁ := c.bulk_limit hd hg hh hc (Ioo_subset_Ioc_self ht) hx ha' hb' he'
    have h₂ := c.edge_limit hd hg (Ioo_subset_Ioc_self ht) hx ha' hb' he'
    exact (h₁.add h₂).congr' (Eventually.of_forall fun j =>
      (c.split_slope hd hg hh x (he' j).1 (he' j).2.1 (he' j).2.2).symm)
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
    obtain ⟨ha',he⟩ := tendsto_nhdsWithin_iff.mp ha
    have hev : ∀ᶠ j in atTop, 0 < a j ∧ a j < t ∧ t ≤ h := by
      filter_upwards [ha'.eventually (lt_mem_nhds ht.1),he] with j h₁ h₂ using ⟨h₁,h₂,ht.2.le⟩
    exact (lim ha' tendsto_const_nhds hev).congr' (Eventually.of_forall fun j => slope_comm _ _ _)
  · refine tendsto_iff_seq_tendsto.mpr fun b hb => ?_
    obtain ⟨hb',he⟩ := tendsto_nhdsWithin_iff.mp hb
    refine lim tendsto_const_nhds hb' ?_
    filter_upwards [he,hb'.eventually (gt_mem_nhds ht.2)] with j h₁ h₂ using ⟨ht.1,h₁,h₂.le⟩

/-- The two corrected state components solve their clipped equations at interior points
and times strictly inside a window of length at most one, for admissible data. -/
theorem Corrects.time_eq {c : Collar Ω ρ} {p : Model} {F : X → Fin 2 → ℝ}
    {G : ℝ → X → Fin 2 → ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1)
    (ht : t ∈ Ioo 0 h) (hx : x ∈ Ω) (i : Fin 2) :
    HasDerivAt (fun r => c.state p F G r x i)
      (p.d i * Δ (fun z => c.state p F G t z i) x + p.reaction (c.state p F G t x) i) t := by
  have hb : Controlled Ω h (fun s y => G s y i) (dx (dx (c.kernel (p.d i)))) :=
    fun _ hx => c.local_hessian hf hg hh i hx
  have hk := (c.estimate_kernel (p.hd i) Ω).reg
  have h₁ := c.act_time hk (hf i).1 ht.1 x
  have h₂ := c.time_past (p.hd i) (hg.source i) hh (c.control_rate (p.hd i) (hg.source i) hb) ht hx
  refine (h₁.fun_add h₂).congr_deriv ?_
  have ht' := Ioo_subset_Ioc_self ht
  rw [← add_assoc]
  change layer Ω (c.rate (p.d i)) (fun z => F z i) (fun s y => G s y i) t x + G t x i = _
  rw [c.rate_equation (p.hd i) (hf i).1 (hg.source i) hh hb ht' hx,
    hg.eqn t ht' x (subset_closure hx) i]
  change p.d i * Δ (fun z => c.state p F G t z i) x + _ + _ = _
  unfold layer
  ring

private lemma joint_one {u v : ℝ → X → ℝ} (ho : IsOpen Ω)
    (h₁ : ∀ t ∈ Ioo 0 h, ∀ x ∈ Ω, HasDerivAt (fun s => u s x) (v t x) t)
    (h₂ : ∀ t ∈ Ioo 0 h, ∀ x ∈ Ω, DifferentiableAt ℝ (u t) x)
    (hv : ContinuousOn (Function.uncurry v) (Ioo 0 h ×ˢ Ω))
    (hD : ContinuousOn (fun q : ℝ × X => D (u q.1) q.2) (Ioo 0 h ×ˢ Ω)) :
    ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 h ×ˢ Ω) := by
  let S := Ioo 0 h ×ˢ Ω
  let L := fun p : ℝ × X => (v p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ X +
    (D (u p.1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ X)
  have hS : IsOpen S := isOpen_Ioo.prod ho
  have hc : ContinuousOn L S :=
    (hv.smul continuousOn_const).add (hD.clm_comp continuousOn_const)
  have hd : ∀ p ∈ S, HasFDerivAt (Function.uncurry u) (L p) p := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hp : 0 < ε / 2 := by positivity
    have hspace := (h₂ a ha x hx).hasFDerivAt.isLittleO.def hp
    have hv' := hv.continuousAt (hS.mem_nhds (show (a,x) ∈ S from ⟨ha,hx⟩))
    have hn : ∀ᶠ p in 𝓝 (a,x), p ∈ S ∧ dist (v p.1 p.2) (v a x) < ε / 2 :=
      (eventually_mem_set.mpr (hS.mem_nhds ⟨ha,hx⟩)).and
        (hv'.tendsto.eventually (ball_mem_nhds _ hp))
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hn
    filter_upwards [ball_mem_nhds (a,x) hδ,
      continuous_snd.continuousAt.tendsto.eventually hspace] with q hq hs
    have hdq := max_lt_iff.mp (show max (dist q.1 a) (dist q.2 x) < δ from hq)
    have htime : ‖u q.1 q.2 - u a q.2 - v a x * (q.1 - a)‖ ≤ ε / 2 * ‖q.1 - a‖ := by
      let f := fun r => u r q.2 - v a x * r
      have ht : ∀ r ∈ ball a δ, HasDerivAt f (v r q.2 - v a x) r := by
        intro r hr
        obtain ⟨⟨h₀,h₃⟩,-⟩ := hb (y := (r,q.2)) (max_lt hr hdq.2)
        simpa only [f,mul_one] using (h₁ r h₀ q.2 h₃).fun_sub ((hasDerivAt_id' r).const_mul (v a x))
      have hbound : ∀ r ∈ ball a δ, ‖v r q.2 - v a x‖ ≤ ε / 2 := by
        intro r hr
        rw [← dist_eq_norm_sub]
        exact (hb (y := (r,q.2)) (max_lt hr hdq.2)).2.le
      rw [show u q.1 q.2 - u a q.2 - v a x * (q.1 - a) = f q.1 - f a by unfold f; ring]
      exact (convex_ball a δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (ht r hr).hasDerivWithinAt) hbound (mem_ball_self hδ) hdq.1
    change ‖u a q.2 - u a x - D (u a) x (q.2 - x)‖ ≤ ε / 2 * ‖q.2 - x‖ at hs
    change ‖u q.1 q.2 - u a x - (v a x * (q.1 - a) + D (u a) x (q.2 - x))‖ ≤
      ε * max ‖q.1 - a‖ ‖q.2 - x‖
    rw [show u q.1 q.2 - u a x - (v a x * (q.1 - a) + D (u a) x (q.2 - x)) =
      (u q.1 q.2 - u a q.2 - v a x * (q.1 - a)) + (u a q.2 - u a x - D (u a) x (q.2 - x)) by ring]
    refine (norm_add_le _ _).trans ((add_le_add htime hs).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (le_max_left ‖q.1 - a‖ ‖q.2 - x‖) hp.le,
      mul_le_mul_of_nonneg_left (le_max_right ‖q.1 - a‖ ‖q.2 - x‖) hp.le]
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hS]
  exact ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr (hc.congr fun q hq => (hd q hq).fderiv)⟩

/-- For admissible data on a window of length at most one the corrected state is jointly
continuous at positive times throughout the closed domain. -/
theorem Corrects.cont {c : Collar Ω ρ} {p : Model} {F : X → Fin 2 → ℝ}
    {G : ℝ → X → Fin 2 → ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1) :
    ContinuousOn (Function.uncurry (c.state p F G)) (Ioc 0 h ×ˢ closure Ω) := by
  exact continuousOn_pi.mpr fun i => c.layer_cont (c.estimate_kernel (p.hd i) _)
    (hf i).1 (hg.source i) hh

/-- With admissible initial data, the corrected state on a window of length at most one
is jointly `C¹` in time and space on its open interior cylinder, component by component. -/
theorem Corrects.joint {c : Collar Ω ρ} {p : Model} {F : X → Fin 2 → ℝ}
    {G : ℝ → X → Fin 2 → ℝ} (hg : c.Corrects p h B F G) (hf : p.Box Ω F) (hh : h ≤ 1)
    (i : Fin 2) : ContDiffOn ℝ 1 (fun q : ℝ × X => c.state p F G q.1 q.2 i) (Ioo 0 h ×ˢ Ω) := by
  let u := fun t x => c.state p F G t x i
  let v := fun t x => p.d i * Δ (u t) x + p.reaction (c.state p F G t x) i
  have hb : Controlled Ω h (fun s y => G s y i) (dx (dx (c.kernel (p.d i)))) :=
    fun _ hx => c.local_hessian hf hg hh i hx
  refine joint_one (u := u) (v := v) c.isOpen (fun _ ht _ hx => hg.time_eq hf hh ht hx i)
    (fun _ ht _ _ => (hg.boundary_regular hf hh (Ioo_subset_Ioc_self ht) i).1.differentiable
      one_ne_zero _) ?_ ?_
  · have hc := c.hessian_cont (p.hd i) (hf i).1 (hg.source i) hh hb
    have hl : ContinuousOn (fun q : ℝ × X => Δ (u q.1) q.2) (Ioo 0 h ×ˢ Ω) := by
      simp only [trace_lap]
      exact (traceForm (n := n)).continuous.comp_continuousOn (hc.mono (prod_mono_left
        Ioo_subset_Ioc_self))
    obtain ⟨_,hp,-⟩ := p.reaction_bounds
    exact (continuousOn_const.mul hl).add ((continuous_apply i).comp_continuousOn
      (hp.continuous.comp_continuousOn ((hg.cont hf hh).mono
        (prod_mono Ioo_subset_Ioc_self subset_closure))))
  · obtain ⟨_,ha⟩ := c.estimate_grad (p.hd i) c.compact
    refine ((c.layer_cont ha (hf i).1 (hg.source i) hh).mono
      (prod_mono Ioo_subset_Ioc_self subset_closure)).congr ?_
    exact fun q hq => (c.spatial (p.hd i) (hf i).1 (hg.source i) hh
      (Ioo_subset_Ioc_self hq.1) q.2).fderiv

end Second

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
