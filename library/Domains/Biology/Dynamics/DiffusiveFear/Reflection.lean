/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HeatKernel
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr

/-!
# The reflected term in the diffusive model

Reflect the evaluation point, keeping the integration variable inside the domain.
At the boundary the differential of the reflection reverses the normal. In the
collar it differs from an isometry by at most a constant times the distance from
the image to any source point. Thus the second derivatives in the heat defect
cost only one inverse diffusion length, just like the first derivatives.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology InnerProductSpace Metric Laplacian Real
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.PDE.HeatKernel
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma smooth_cutoff {K U : Set X} (hc : IsCompact K) (ho : IsOpen U) (h : K ⊆ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨W, hw, hkw, hwu, -⟩ := exists_open_between_and_isCompact_closure hc ho h
  obtain ⟨S, hs, hks, hsw⟩ := hc.exists_isOpen_closure_subset (hw.mem_nhdsSet.mpr hkw)
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hw isClosed_closure hsw
  refine ⟨χ, hχ, fun x => hχr (mem_range_self x), by rwa [tsupport, hχs], fun x hx => ?_⟩
  filter_upwards [hs.mem_nhds (hks hx)] with z hz using (hχ1 z).mp (subset_closure hz)

private lemma smooth_shift (hr : ContDiff ℝ ∞ ρ) {K : Set X} (hc : IsCompact K)
    (h : ∀ x ∈ K, fderiv ℝ ρ x ≠ 0) :
    ∃ V : X → X, ContDiff ℝ ∞ V ∧ ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, gradient ρ x ≠ 0 ∧ V x = (2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x := by
  have hg : ContDiff ℝ ∞ (gradient ρ) :=
    (toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp (hr.fderiv_right (by simp))
  let W := {x | gradient ρ x ≠ 0}
  have hw : IsOpen W := isOpen_ne_fun hg.continuous continuous_const
  have hkw : K ⊆ W := by
    intro x hx hg0
    apply h x hx
    rw [← toDual_gradient, show gradient ρ x = 0 from hg0, map_zero]
  obtain ⟨ψ, hψ, hψr, hψs, hψ1⟩ := smooth_cutoff hc hw hkw
  let q := fun x => ‖gradient ρ x‖ ^ 2 + (1 - ψ x)
  have hq : ∀ x, q x ≠ 0 := by
    intro x
    by_cases hx : gradient ρ x = 0
    · have he : ψ x = 0 := by
        by_contra hn
        exact hψs (subset_tsupport ψ hn) hx
      simp [q, hx, he]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
        (sub_nonneg.mpr (hψr x).2)).ne'
  have hqs : ContDiff ℝ ∞ q := (hg.norm_sq ℝ).add (contDiff_const.sub hψ)
  refine ⟨fun x => (2 / q x) • gradient ρ x, (contDiff_const.div hqs hq).smul hg,
    interior {x | ψ x = 1}, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.mpr
      (hψ1 x hx), fun x hx => ?_⟩
  have he : ψ x = 1 := interior_subset hx
  exact ⟨hψs (subset_tsupport ψ (show ψ x ≠ 0 by simp [he])), by simp [q, he]⟩

private lemma reflected_side (hr : ContDiff ℝ ∞ ρ) {K : Set X} (hc : IsCompact K)
    {V : X → X} (hv : ContDiff ℝ ∞ V) (h : ∀ x ∈ K, ρ x = 0 ∧ fderiv ℝ ρ x (V x) = 2) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ρ x ≤ 0 → -ρ x / 2 ≤ ρ (x - ρ x • V x) := by
  let P : X × ℝ → X := fun p => p.1 - (p.2 * ρ p.1) • V p.1
  have hp : Continuous P := continuous_fst.sub
    ((continuous_snd.mul (hr.continuous.comp continuous_fst)).smul
      (hv.continuous.comp continuous_fst))
  have ho : IsOpen {p : X × ℝ | 3 / 2 < fderiv ℝ ρ (P p) (V p.1)} :=
    isOpen_lt continuous_const (((hr.continuous_fderiv (by simp)).comp hp).clm_apply
      (hv.continuous.comp continuous_fst))
  have hs : K ×ˢ Icc (0 : ℝ) 1 ⊆ {p : X × ℝ | 3 / 2 < fderiv ℝ ρ (P p) (V p.1)} := by
    rintro ⟨x,t⟩ ⟨hx,-⟩
    simp [P, (h x hx).1, (h x hx).2]
    norm_num
  obtain ⟨U, W, hu, -, hku, hw, ht⟩ := generalized_tube_lemma hc isCompact_Icc ho hs
  refine ⟨U, hu, hku, fun x hx hn => ?_⟩
  let f := fun t : ℝ => ρ (P (x,t))
  let f' := fun t : ℝ => fderiv ℝ ρ (P (x,t)) (-ρ x • V x)
  have hf : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hp' : HasDerivAt (fun s : ℝ => P (x,s)) (-ρ x • V x) t := by
      simpa [P, neg_smul] using ((((hasDerivAt_id' t).mul_const (ρ x)).smul_const
        (V x)).const_sub x)
    exact ((hr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp')
  obtain ⟨t, hti, he⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn (fun t _ => hf t)
  have hb : 3 / 2 < fderiv ℝ ρ (P (x,t)) (V x) := ht ⟨hx, hw (Ioo_subset_Icc_self hti)⟩
  change fderiv ℝ ρ (P (x,t)) (-ρ x • V x) = _ at he
  rw [map_smul, smul_eq_mul] at he
  have hle := mul_le_mul_of_nonneg_left hb.le (neg_nonneg.mpr hn)
  rw [he] at hle
  simp only [f, P, one_mul, zero_mul, zero_smul, sub_zero, div_one] at hle
  linarith

/-- Data of a smooth reflection `x - ρ x • V x` for the two diffusion terms.
The cutoff is one near the frontier. On its closed support the vector field is
twice the gradient divided by its squared norm, and on the inner part the image
is separated from every point of `Ω` by at least `|ρ x| / L`. -/
structure Collar (Ω : Set X) (ρ : X → ℝ) where
  /-- The defining function is smooth. -/
  smooth : ContDiff ℝ ∞ ρ
  /-- The domain is its strict negative sublevel set. -/
  domain : Ω = {x | ρ x < 0}
  /-- The closure is compact. -/
  compact : IsCompact (closure Ω)
  /-- The cutoff. -/
  χ : X → ℝ
  /-- The normalized direction field, extended off the collar. -/
  V : X → X
  /-- The cutoff is smooth. -/
  smoothχ : ContDiff ℝ ∞ χ
  /-- The direction field is smooth. -/
  smoothV : ContDiff ℝ ∞ V
  /-- The range of the cutoff lies in the unit interval. -/
  rangeχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  /-- The reflected term is unweighted near the boundary. -/
  near : ∀ x ∈ frontier Ω, χ =ᶠ[𝓝 x] fun _ => 1
  /-- The direction reverses the normal to the level set. -/
  formula : ∀ x ∈ tsupport χ, gradient ρ x ≠ 0 ∧ V x = (2 / ‖gradient ρ x‖ ^ 2) • gradient ρ x
  /-- The uniform separation constant. -/
  L : ℝ
  /-- The separation constant is positive. -/
  pos : 0 < L
  /-- Separation holds even for source points in the closure. -/
  sep : ∀ x ∈ closure Ω, x ∈ tsupport χ → ∀ y ∈ closure Ω, |ρ x| ≤ L * ‖x - ρ x • V x - y‖

/-- By `closure_lt_subset_le`, a smooth real function is nonpositive on the
closure of its negative set. -/
lemma nonpos_closure (hr : ContDiff ℝ ∞ ρ) (he : Ω = {x | ρ x < 0}) :
    ∀ x ∈ closure Ω, ρ x ≤ 0 := by
  subst Ω
  exact fun _ hx => closure_lt_subset_le (g := fun _ => (0 : ℝ)) hr.continuous continuous_const hx

/-- By `frontier_lt_subset_eq`, a smooth real function vanishes on the
frontier of its negative set. -/
lemma zero_frontier (hr : ContDiff ℝ ∞ ρ) (he : Ω = {x | ρ x < 0}) :
    ∀ x ∈ frontier Ω, ρ x = 0 := by
  subst Ω
  exact fun _ hx => frontier_lt_subset_eq (g := fun _ => (0 : ℝ)) hr.continuous continuous_const hx

/-- A smooth defining function with nonzero differential on its zero set gives a
reflection collar for a smooth bounded domain that is its strict negative sublevel set. -/
theorem exists_collar (hΩ : IsSmoothBoundedDomain Ω) (hr : ContDiff ℝ ∞ ρ)
    (he : Ω = {x | ρ x < 0}) (h0 : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) : Nonempty (Collar Ω ρ) := by
  have hc := hΩ.isBounded.isCompact_closure
  have hk := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hz := zero_frontier hr he
  obtain ⟨V, hv, W, hw, hkw, hform⟩ := smooth_shift hr hk (fun x hx => h0 x (hz x hx))
  have hd : ∀ x ∈ frontier Ω, ρ x = 0 ∧ fderiv ℝ ρ x (V x) = 2 := by
    intro x hx
    obtain ⟨hne, hvx⟩ := hform x (hkw hx)
    refine ⟨hz x hx, ?_⟩
    rw [hvx, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  obtain ⟨U, hu, hku, hs⟩ := reflected_side hr hk hv hd
  obtain ⟨χ, hχ, hrχ, hsub, hnear⟩ := smooth_cutoff hk (hw.inter hu) (subset_inter hkw hku)
  have hR : Continuous (fun x => x - ρ x • V x) :=
    continuous_id.sub (hr.continuous.smul hv.continuous)
  obtain ⟨r, hball⟩ := (isBounded_iff_subset_closedBall (0 : X)).mp
    (hc.union (hc.image hR)).isBounded
  obtain ⟨A, hA⟩ := hr.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : X) r) (isCompact_closedBall _ _)
  refine ⟨⟨hr, he, hc, χ, V, hχ, hv, hrχ, hnear, fun x hx => hform x (hsub hx).1,
    2 * A + 1, by positivity, fun x hx hxχ y hy => ?_⟩⟩
  have hn := nonpos_closure hr he
  have hb := hA.norm_sub_le (hball (Or.inr (mem_image_of_mem _ hx))) (hball (Or.inl hy))
  rw [Real.norm_eq_abs] at hb
  rw [abs_of_nonpos (hn x hx)]
  linarith [hs x (hsub hxχ).2 (hn x hx), hn y hy,
    (le_abs_self _).trans hb, norm_nonneg (x - ρ x • V x - y)]

namespace Collar

variable (c : Collar Ω ρ)

/-- Reflection of the evaluation point, extended smoothly to the ambient space. -/
def R (x : X) : X := x - ρ x • c.V x

/-- The extended reflection is smooth. -/
theorem smoothR : ContDiff ℝ ∞ c.R :=
  contDiff_id.sub (c.smooth.smul c.smoothV)

private def Q (x : X) : X ≃ₗᵢ[ℝ] X :=
  (Submodule.span ℝ {gradient ρ x})ᗮ.reflection

private lemma differential {x : X} (hx : x ∈ tsupport c.χ) (e : X) :
    fderiv ℝ c.R x e = Q (ρ := ρ) x e - ρ x • fderiv ℝ c.V x e := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).fun_sub
    (((c.smooth.differentiable (by simp)) x).hasFDerivAt.fun_smul
      ((c.smoothV.differentiable (by simp)) x).hasFDerivAt)
  unfold R Q
  rw [show fderiv ℝ (fun z => z - ρ z • c.V z) x = _ from h.fderiv,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, inner_gradient_left, (c.formula x hx).2,
    RCLike.ofReal_real_eq_id, id_eq, div_eq_mul_inv]
  module

/-- At every frontier point the reflection fixes the point and its differential
negates the defining function's gradient. -/
lemma boundary {x : X} (hx : x ∈ frontier Ω) :
    c.R x = x ∧ fderiv ℝ c.R x (gradient ρ x) = -gradient ρ x := by
  have hz := zero_frontier c.smooth c.domain x hx
  have hs : x ∈ tsupport c.χ := subset_tsupport _ (show c.χ x ≠ 0 by
    rw [(c.near x hx).eq_of_nhds]; exact one_ne_zero)
  refine ⟨by simp [R, hz], ?_⟩
  rw [c.differential hs, hz, zero_smul, sub_zero, Q, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]

include c in
/-- Every direction in which the defining function decreases at a boundary point
enters the domain for all sufficiently small positive steps. -/
theorem inward {x v : X} (hx : x ∈ frontier Ω) (hv : fderiv ℝ ρ x v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω := by
  have hd := (c.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
  have h := hd.tendsto_slope_zero_right
  filter_upwards [h.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with t hlt ht
  rw [c.domain, mem_ofPred_eq]
  rw [zero_frontier c.smooth c.domain x hx, sub_zero, smul_eq_mul] at hlt
  exact neg_of_mul_neg_right hlt (inv_nonneg.mpr (le_of_lt ht))

include c in
/-- The spatial derivative within the closed domain is unique at every point. -/
theorem uniqueDiff : UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  have ho : IsOpen Ω := by rw [c.domain]; exact isOpen_lt c.smooth.continuous continuous_const
  by_cases hi : x ∈ Ω
  · exact (ho.uniqueDiffOn x hi).mono subset_closure
  have hfr : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hx, hi⟩
  have hne := (c.formula x (subset_tsupport _ (show c.χ x ≠ 0 by
    rw [(c.near x hfr).eq_of_nhds]; exact one_ne_zero))).1
  let S := Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x)
  have hs : {v | fderiv ℝ ρ x v < 0} ⊆ (S : Set X) := by
    intro v hv
    exact Submodule.subset_span (mem_tangentConeAt_of_add_smul_mem
      (tendsto_id.mono_right (nhdsGT_le_nhdsNE (0 : ℝ)))
      ((c.inward hfr hv).mono fun _ ht => subset_closure ht))
  have hp : fderiv ℝ ρ x (-gradient ρ x) < 0 := by
    rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
  have htop := S.eq_top_of_nonempty_interior' ⟨-gradient ρ x,
    mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt (fderiv ℝ ρ x).continuous continuous_const).mem_nhds hp) hs)⟩
  rw [uniqueDiffWithinAt_iff]
  exact ⟨show Dense (S : Set X) by rw [htop]; exact dense_univ, subset_closure hx⟩

/-- Adding the reflected term cancels the normal derivative of any smooth spatial
profile at each boundary point. -/
theorem cancel {F : X → ℝ} (hf : ContDiff ℝ ∞ F) {x : X} (hx : x ∈ frontier Ω) :
    fderiv ℝ (fun z => F z + c.χ z * F (c.R z)) x (gradient ρ x) = 0 := by
  have he : (fun z => F z + c.χ z * F (c.R z)) =ᶠ[𝓝 x] fun z => F z + F (c.R z) := by
    filter_upwards [c.near x hx] with z hz
    rw [hz, one_mul]
  have h := hf.differentiable (by simp)
  have ha := (h x).hasFDerivAt.fun_add ((h (c.R x)).hasFDerivAt.comp x
    (c.smoothR.differentiable (by simp) x).hasFDerivAt)
  rw [he.fderiv_eq, show fderiv ℝ (fun z => F z + F (c.R z)) x = _ from ha.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    (c.boundary hx).2, (c.boundary hx).1, map_neg, add_neg_cancel]

local notation "D" => fderiv ℝ

private lemma second {F : X → ℝ} (hf : ContDiff ℝ ∞ F) (x y e : X) :
    D (D (fun w => c.χ w * F (c.R w - y))) x e e =
      D (D c.χ) x e e * F (c.R x - y) + 2 * D c.χ x e * D F (c.R x - y) (D c.R x e) +
      c.χ x * (D (D F) (c.R x - y) (D c.R x e) (D c.R x e) +
        D F (c.R x - y) (D (D c.R) x e e)) := by
  have hχ := c.smoothχ.differentiable (by simp)
  have hr := c.smoothR.differentiable (by simp)
  have h := hf.differentiable (by simp)
  have hg := fun z => (h (c.R z - y)).hasFDerivAt.comp z ((hr z).hasFDerivAt.sub_const y)
  have he : D (fun w => c.χ w * F (c.R w - y)) = fun w =>
      c.χ w • (D F (c.R w - y)).comp (D c.R w) + F (c.R w - y) • D c.χ w :=
    funext fun z => ((hχ z).hasFDerivAt.fun_mul (hg z)).fderiv
  have hf' : ContDiff ℝ ∞ (D F) := hf.fderiv_right (by simp)
  have hr' : ContDiff ℝ ∞ (D c.R) := c.smoothR.fderiv_right (by simp)
  have hχ' : ContDiff ℝ ∞ (D c.χ) := c.smoothχ.fderiv_right (by simp)
  have hdf := (hf'.differentiable (by simp) (c.R x - y)).hasFDerivAt.comp x
    ((hr x).hasFDerivAt.sub_const y)
  have hprod := ((hχ x).hasFDerivAt.fun_smul
    (hdf.clm_comp (hr'.differentiable (by simp) x).hasFDerivAt)).fun_add
      ((hg x).fun_smul (hχ'.differentiable (by simp) x).hasFDerivAt)
  rw [he, show D (fun w => c.χ w • (D F (c.R w - y)).comp (D c.R w) +
      F (c.R w - y) • D c.χ w) x = _ from hprod.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, Function.comp_apply,
    smul_eq_mul]
  ring

private lemma frame_bounds : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ closure Ω, x ∈ tsupport c.χ →
    ∀ y ∈ closure Ω, ∀ e : X, ‖e‖ = 1 →
    ‖D c.χ x e‖ ≤ A ∧ ‖D (D c.χ) x e e‖ ≤ A ∧ ‖D c.R x e‖ ≤ A ∧
    ‖D (D c.R) x e e‖ ≤ A ∧ ‖D c.R x e - Q (ρ := ρ) x e‖ ≤ A * ‖c.R x - y‖ := by
  have hr' : ContDiff ℝ ∞ (D c.R) := c.smoothR.fderiv_right (by simp)
  have hχ' : ContDiff ℝ ∞ (D c.χ) := c.smoothχ.fderiv_right (by simp)
  have hV' := c.smoothV.continuous_fderiv (by simp)
  let b := fun x => 1 + (‖D c.χ x‖ + ‖D (D c.χ) x‖ + ‖D c.R x‖ + ‖D (D c.R) x‖ +
    c.L * ‖D c.V x‖)
  have hb : Continuous b := continuous_const.add ((((hχ'.continuous.norm.add
    (hχ'.continuous_fderiv (by simp)).norm).add hr'.continuous.norm).add
      (hr'.continuous_fderiv (by simp)).norm).add (continuous_const.mul hV'.norm))
  obtain ⟨B, hB⟩ := c.compact.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun x hx hχ y hy e he => ?_⟩
  have hb' := le_trans ((le_abs_self (b x)).trans (hB x hx)) (le_max_right 1 B)
  unfold b at hb'
  have hp := c.pos
  have hn := mul_nonneg hp.le (norm_nonneg (D c.V x))
  have h1 := (D c.χ x).le_opNorm e
  have h2 := (D (D c.χ) x).le_opNorm e
  have h3 := (D c.R x).le_opNorm e
  have h4 := (D (D c.R) x).le_opNorm e
  have h5 := (D c.V x).le_opNorm e
  have h6 := (D (D c.χ) x e).le_opNorm e
  have h7 := (D (D c.R) x e).le_opNorm e
  simp only [he, mul_one] at h1 h2 h3 h4 h5 h6 h7
  have hχn := norm_nonneg (D c.χ x)
  have hχn' := norm_nonneg (D (D c.χ) x)
  have hrn := norm_nonneg (D c.R x)
  have hrn' := norm_nonneg (D (D c.R) x)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [c.differential hχ, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ c.L * ‖c.R x - y‖ * ‖D c.V x‖ := mul_le_mul (c.sep x hx hχ y hy) h5
      (norm_nonneg _) (by positivity)
    _ = c.L * ‖D c.V x‖ * ‖c.R x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma directional_error : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closure Ω, x ∈ tsupport c.χ →
    ∀ y ∈ closure Ω, ∀ F : X → ℝ, ContDiff ℝ ∞ F → ∀ e : X, ‖e‖ = 1 →
      ‖c.χ x * D (D F) (c.R x - y) (Q (ρ := ρ) x e) (Q (ρ := ρ) x e) -
        D (D (fun w => c.χ w * F (c.R w - y))) x e e‖ ≤
        B * (‖F (c.R x - y)‖ + ‖D F (c.R x - y)‖ + ‖c.R x - y‖ * ‖D (D F) (c.R x - y)‖) := by
  obtain ⟨A, hA, ha⟩ := c.frame_bounds
  have h0 : 0 < A := by linarith
  refine ⟨A * (A + 1) + A + 2 * A * A + A, by positivity, ?_⟩
  intro x hx hχ y hy F hf e he
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha x hx hχ y hy e he
  let q := Q (ρ := ρ) x e
  let v := D c.R x e
  let z := c.R x - y
  let H := D (D F) z
  let T := ‖F z‖ + ‖D F z‖ + ‖z‖ * ‖H‖
  have hq : ‖q‖ = 1 := by simpa [q] using he
  have hv : ‖v‖ ≤ A := h₃
  have hd : ‖q - v‖ ≤ A * ‖z‖ := by rw [norm_sub_rev]; exact h₅
  have hχ' : ‖c.χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (c.rangeχ x).1]; exact (c.rangeχ x).2
  have hF : ‖F z‖ ≤ T := by
    unfold T
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have hD : ‖D F z‖ ≤ T := by
    unfold T
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have hH : ‖z‖ * ‖H‖ ≤ T := le_add_of_nonneg_left (by positivity)
  have hT := (norm_nonneg _).trans hF
  have hdiff : ‖H q q - H v v‖ ≤ A * (A + 1) * T := by
    rw [show H q q - H v v = H (q - v) q + H v (q - v) by
      simp only [map_sub, sub_apply]; ring]
    calc
      _ ≤ ‖H (q - v) q‖ + ‖H v (q - v)‖ := norm_add_le _ _
      _ ≤ ‖H (q - v)‖ * ‖q‖ + ‖H v‖ * ‖q - v‖ := add_le_add
        ((H (q - v)).le_opNorm _) ((H v).le_opNorm _)
      _ ≤ ‖H‖ * ‖q - v‖ * ‖q‖ + ‖H‖ * ‖v‖ * ‖q - v‖ := by
        gcongr <;> exact H.le_opNorm _
      _ ≤ ‖H‖ * (A * ‖z‖) * 1 + ‖H‖ * A * (A * ‖z‖) := by rw [hq]; gcongr
      _ = A * (A + 1) * (‖z‖ * ‖H‖) := by ring
      _ ≤ _ := by gcongr
  rw [c.second hf x y e]
  change ‖c.χ x * H q q - (D (D c.χ) x e e * F z + 2 * D c.χ x e * D F z v +
      c.χ x * (H v v + D F z (D (D c.R) x e e)))‖ ≤ _
  rw [show c.χ x * H q q - (D (D c.χ) x e e * F z + 2 * D c.χ x e * D F z v +
      c.χ x * (H v v + D F z (D (D c.R) x e e))) =
      c.χ x * (H q q - H v v) - D (D c.χ) x e e * F z -
      2 * D c.χ x e * D F z v - c.χ x * D F z (D (D c.R) x e e) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hDv := ((D F z).le_opNorm v).trans (mul_le_mul hD hv (norm_nonneg _) hT)
  have hDR := ((D F z).le_opNorm (D (D c.R) x e e)).trans (mul_le_mul hD h₄ (norm_nonneg _) hT)
  calc
    _ ≤ 1 * (A * (A + 1) * T) + A * T + 2 * A * (T * A) + 1 * (T * A) := by gcongr
    _ = (A * (A + 1) + A + 2 * A * A + A) * T := by ring

private lemma trace_error : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    ∀ F : X → ℝ, ContDiff ℝ ∞ F →
      ‖c.χ x * Δ F (c.R x - y) - Δ (fun w => c.χ w * F (c.R w - y)) x‖ ≤
        B * (‖F (c.R x - y)‖ + ‖D F (c.R x - y)‖ + ‖c.R x - y‖ * ‖D (D F) (c.R x - y)‖) := by
  obtain ⟨B, hB, hb⟩ := c.directional_error
  refine ⟨(n : ℝ) * B + 1, by positivity, fun x hx y hy F hf => ?_⟩
  by_cases hχ : x ∈ tsupport c.χ
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F (b.map (Q (ρ := ρ) x)),
      laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      OrthonormalBasis.map_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      hb x hx hχ y hy F hf (b i) (b.norm_eq_one i)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hχ
    have he : (fun w => c.χ w * F (c.R w - y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hz] with w hw
      simp [hw]
    rw [(laplacian_congr_nhds he).eq_of_nhds, hz.eq_of_nhds]
    simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun _ : X => (0 : ℝ))
      (EuclideanSpace.basisFun (Fin n) ℝ), iteratedFDeriv_two_apply]
    simp only [Pi.zero_apply, zero_mul, fderiv_fun_const, fderiv_zero, zero_apply,
      Finset.sum_const_zero, sub_self, norm_zero]
    positivity

/-- At positive time `h` the spatial differential of the Euclidean heat kernel
at `z` is the inner product with `z` scaled by `-Gₕ(z)/(2h)`. -/
private lemma gaussian_first {h : ℝ} (hh : 0 < h) (z : X) :
    D (heatKernel X h) z = (-heatKernel X h z / (2 * h)) • innerSL ℝ z := by
  have hq := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.fun_neg.mul_const (4 * h)⁻¹).exp
  unfold heatKernel
  simp only [div_eq_mul_inv]
  simp only [id_eq] at hq
  rw [(hq.const_mul _).fderiv]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    add_apply, neg_apply, smul_eq_mul, two_smul]
  field_simp
  ring

/-- At time `h > 0` and displacement `z`, the norms of the first and second spatial
heat kernel derivatives are bounded by the kernel times `‖z‖/(2h)` and
`1/(2h) + ‖z‖²/(4h²)`, respectively. -/
private lemma gaussian_bounds {h : ℝ} (hh : 0 < h) (z : X) :
    ‖D (heatKernel X h) z‖ ≤ heatKernel X h z * ‖z‖ / (2 * h) ∧
    ‖D (D (heatKernel X h)) z‖ ≤ heatKernel X h z * (1 / (2 * h) + ‖z‖ ^ 2 / (4 * h ^ 2)) := by
  have hp := heatKernel_pos hh z
  have hi : ‖innerSL ℝ z‖ ≤ ‖z‖ := by simp
  have h₁ : ‖D (heatKernel X h) z‖ ≤ heatKernel X h z * ‖z‖ / (2 * h) := by
    rw [gaussian_first hh, norm_smul, norm_div, norm_neg, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h), div_mul_eq_mul_div]
    gcongr
  refine ⟨h₁, ?_⟩
  have hf : ContDiff ℝ ∞ (heatKernel X h) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp
  have hd := (hf.differentiable (by simp) z).hasFDerivAt.fun_neg.mul_const (2 * h)⁻¹
  have hD : D (heatKernel X h) = fun x => (-heatKernel X h x * (2 * h)⁻¹) • innerSL ℝ x := by
    funext x
    rw [gaussian_first hh, div_eq_mul_inv]
  rw [hD, (hd.fun_smul (innerSL ℝ (E := X)).hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_mul, norm_neg, norm_inv,
    Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h),
    norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h), norm_neg]
  calc
    _ ≤ heatKernel X h z * (2 * h)⁻¹ * 1 +
        (2 * h)⁻¹ * (heatKernel X h z * ‖z‖ / (2 * h)) * ‖z‖ := by
      gcongr
      exact norm_innerSL_le ℝ
    _ = _ := by field_simp; ring

/-- For `d > 0` and `0 < t ≤ 1`, the sum of the norms of the heat kernel at time `dt`,
its spatial derivative, and its second spatial derivative weighted by the displacement
norm is at most `A/√t` times the kernel at time `2dt`, uniformly in the displacement. -/
lemma gaussian_loss {d : ℝ} (hd : 0 < d) : ∃ A : ℝ, 0 < A ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : X,
      ‖heatKernel X (d * t) z‖ + ‖D (heatKernel X (d * t)) z‖ +
        ‖z‖ * ‖D (D (heatKernel X (d * t))) z‖ ≤ A / √t * heatKernel X (2 * (d * t)) z := by
  let p := -(Module.finrank ℝ X : ℝ) / 2
  refine ⟨(1 + 32 / √d) / (2 : ℝ) ^ p, by positivity, ?_⟩
  intro t ht z
  have ht0 := ht.1
  have ht1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  have hh := mul_pos hd ht0
  have hp := heatKernel_pos hh z
  let q := ‖z‖ / √(d * t)
  let u := q ^ 2 / 8
  have hu : 0 ≤ u := by unfold u; positivity
  have he : q + q ^ 3 / 4 ≤ 32 * exp u := by
    have h₂ := Real.pow_div_factorial_le_exp u hu 2
    norm_num [Nat.factorial] at h₂
    have h₁ := Real.add_one_le_exp u
    unfold u at *
    nlinarith [sq_nonneg (q - 1), mul_nonneg (sq_nonneg q) (sq_nonneg (q - 1))]
  have hq : u = ‖z‖ ^ 2 / (8 * (d * t)) := by
    rw [show u = (‖z‖ / √(d * t)) ^ 2 / 8 from rfl, div_pow, Real.sq_sqrt hh.le]
    ring
  have hscale : heatKernel X (d * t) z * exp u = heatKernel X (2 * (d * t)) z / (2 : ℝ) ^ p := by
    unfold heatKernel
    rw [mul_assoc, ← Real.exp_add, hq, show -‖z‖ ^ 2 / (4 * (d * t)) +
      ‖z‖ ^ 2 / (8 * (d * t)) = -‖z‖ ^ 2 / (4 * (2 * (d * t))) by ring,
      show 4 * π * (2 * (d * t)) = 2 * (4 * π * (d * t)) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    change _ = ((2 : ℝ) ^ p * _ * _) / (2 : ℝ) ^ p
    field_simp
  obtain ⟨h₁, h₂⟩ := gaussian_bounds hh z
  rw [Real.norm_of_nonneg hp.le]
  calc
    _ ≤ heatKernel X (d * t) z + heatKernel X (d * t) z * ‖z‖ / (2 * (d * t)) +
        ‖z‖ * (heatKernel X (d * t) z * (1 / (2 * (d * t)) + ‖z‖ ^ 2 / (4 * (d * t) ^ 2))) := by
      gcongr
    _ = heatKernel X (d * t) z * (√t + (q + q ^ 3 / 4) / √d) / √t := by
      have hs := Real.sqrt_pos.mpr hh
      have hd' := Real.sqrt_pos.mpr hd
      have ht' := Real.sqrt_pos.mpr ht0
      rw [show (q + q ^ 3 / 4) / √d = (q + q ^ 3 / 4) * √t / √(d * t) by
        rw [Real.sqrt_mul hd.le]; field_simp]
      unfold q
      generalize heatKernel X (d * t) z = G
      rw [show G + G * ‖z‖ / (2 * (d * t)) + ‖z‖ * (G * (1 / (2 * (d * t)) +
          ‖z‖ ^ 2 / (4 * (d * t) ^ 2))) = G * (1 + ‖z‖ / (d * t) +
          ‖z‖ ^ 3 / (4 * (d * t) ^ 2)) by ring]
      conv_lhs => rw [← Real.sq_sqrt hh.le]
      field_simp
      ring
    _ ≤ heatKernel X (d * t) z * (exp u + 32 * exp u / √d) / √t := by
      have := ht1.trans (Real.one_le_exp_iff.mpr hu)
      gcongr
    _ = (heatKernel X (d * t) z * exp u) * (1 + 32 / √d) / √t := by ring
    _ = _ := by rw [hscale]; ring

/-- The scalar reflected heat term for diffusivity `d`, time `t`, observation
point `x`, and source point `y`. -/
def reflected (d t : ℝ) (x y : X) : ℝ := c.χ x * heatKernel X (d * t) (c.R x - y)

/-- For positive diffusivity, the absolute heat defect of the reflected term
on the closed domain, for `0 < t ≤ 1`, is bounded by a constant times the heat
kernel at twice the diffusion time divided by `√t`. -/
theorem defect {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |deriv (fun s => c.reflected d s x y) t - d * Δ (fun w => c.reflected d t w y) x| ≤
        C / √t * heatKernel X (2 * (d * t)) (c.R x - y) := by
  obtain ⟨A, hA, ha⟩ := gaussian_loss (n := n) hd
  obtain ⟨B, hB, hb⟩ := c.trace_error
  refine ⟨d * (B * A), by positivity, fun t ht x hx y hy => ?_⟩
  have hh := mul_pos hd ht.1
  have hf : ContDiff ℝ ∞ (heatKernel X (d * t)) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp
  have hd' : HasDerivAt (fun s => d * s) d t := by
    simpa using (hasDerivAt_id' t).const_mul d
  have he := ((heatKernel_hasDerivAt_time_eq_laplacian hh (c.R x - y)).comp t hd').const_mul (c.χ x)
  unfold reflected
  rw [show deriv (fun s => c.χ x * heatKernel X (d * s) (c.R x - y)) t = _ from he.deriv,
    ← Real.norm_eq_abs]
  convert (mul_le_mul_of_nonneg_left ((hb x hx y hy _ hf).trans
    (mul_le_mul_of_nonneg_left (ha t ht (c.R x - y)) hB.le)) hd.le) using 1
  · conv_rhs => lhs; rw [← Real.norm_of_nonneg hd.le]
    rw [← norm_mul]
    congr 1
    ring
  · ring

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
