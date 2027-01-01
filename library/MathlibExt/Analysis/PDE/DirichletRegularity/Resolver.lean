/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Regularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar diffusion in flattened coordinates

The factor of the diffusion matrix in the chart is the inverse derivative times the square
root of the diffusion coefficient. Compactness bounds both this factor and its inverse.
-/

open Filter Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology InnerProduct
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
open MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet
open MathlibExt.Analysis.PDE.DirichletRegularity.Regularity

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Scalar

variable {d : ℕ} {n : E d} {r : ℝ} {e : E d ≃ₜ E d} {D : E d → ℝ}

/-- The chart coefficient of a scalar diffusion `D` in the coordinates `x = e y`. -/
@[expose] public def matrix (e : E d ≃ₜ E d) (D : E d → ℝ) :=
  chartMatrix e (fun x => D x • ContinuousLinearMap.id ℝ _)

private def forward (e : E d ≃ₜ E d) (D : E d → ℝ) (y : E d) :=
  √(D (e y)) • fderiv ℝ e.symm (e y)

private def backward (e : E d ≃ₜ E d) (D : E d → ℝ) (y : E d) :=
  (√(D (e y)))⁻¹ • fderiv ℝ e y

/-- A closed cap is compact. -/
public lemma cap_compact (n : E d) (r : ℝ) : IsCompact (cap n r) := by
  refine (isCompact_closedBall (0 : E d) r).of_isClosed_subset ?_ (fun _ hx =>
    mem_closedBall_zero_iff.mpr hx.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ n).continuous)

/-- A closed cap is convex. -/
public lemma cap_convex (n : E d) (r : ℝ) : Convex ℝ (cap n r) := by
  rw [show cap n r = closedBall 0 r ∩ {y | 0 ≤ ⟪n, y⟫} by ext; simp [cap]]
  exact (convex_closedBall _ _).inter (convex_halfSpace_ge (f := innerSL ℝ n)
    ⟨map_add (innerSL ℝ n), map_smul (innerSL ℝ n)⟩ 0)

private def transpose (d : ℕ) : (E d →L[ℝ] E d) →L[ℝ] E d →L[ℝ] E d where
  toFun := fun A => A†
  map_add' := map_add _
  map_smul' := by intro c A; simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- The adjoint of the differential of the inverse chart is `C²` in chart coordinates when
both maps are `C³`. -/
public lemma adjoint_smooth (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) :
    ContDiff ℝ 2 (fun x => (fderiv ℝ e.symm (e x))†) :=
  (transpose d).contDiff.comp ((hi.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).comp
    (he.of_le (by norm_num)))

private lemma matrix_smooth (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hD : ContDiffOn ℝ 2 (D ∘ e) (cap n r)) : ContDiffOn ℝ 2 (matrix e D) (cap n r) := by
  have hB : ContDiff ℝ 2 (fun x => fderiv ℝ e.symm (e x)) :=
    (hi.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).comp (he.of_le (by norm_num))
  have hA : ContDiffOn ℝ 2 (fun x => D (e x) • ContinuousLinearMap.id ℝ (E d)) (cap n r) :=
    hD.smul contDiffOn_const
  exact (hB.contDiffOn.clm_comp hA).clm_comp (adjoint_smooth he hi).contDiffOn

private lemma factorization {x : E d} (hx : 0 < D (e x)) :
    matrix e D x = (forward e D x).comp ((forward e D x)†) := by
  let B := fderiv ℝ e.symm (e x)
  have h : (forward e D x)† = √(D (e x)) • (B†) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, forward,
      smul_apply, smul_apply, real_inner_smul_left,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  change B (D (e x) • ((B†) v)) = √(D (e x)) • B (√(D (e x)) • ((B†) v))
  rw [map_smul, map_smul, smul_smul, Real.mul_self_sqrt hx.le]

private lemma invertible (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    {x : E d} (hx : 0 < D (e x)) :
    ∃ S : E d ≃L[ℝ] E d, (S : E d →L[ℝ] E d) = forward e D x ∧
      (S.symm : E d →L[ℝ] E d) = backward e D x := by
  have h1 : (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x (hi.differentiable (by norm_num) _) (he.differentiable (by norm_num) _),
      show ⇑e.symm ∘ ⇑e = id by ext; simp, fderiv_id]
  have h2 : (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ _ := by
    have h := fderiv_comp (e x) (he.differentiable (by norm_num) (e.symm (e x)))
      (hi.differentiable (by norm_num) (e x))
    rw [e.symm_apply_apply, show ⇑e ∘ ⇑e.symm = id by ext; simp, fderiv_id] at h
    exact h.symm
  have hp : √(D (e x)) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hf : (forward e D x).comp (backward e D x) = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro y
    change √(D (e x)) • fderiv ℝ e.symm (e x) ((√(D (e x)))⁻¹ • fderiv ℝ e x y) = y
    rw [map_smul, smul_inv_smul₀ hp, ← ContinuousLinearMap.comp_apply, h1]
    rfl
  have hb : (backward e D x).comp (forward e D x) = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro y
    change (√(D (e x)))⁻¹ • fderiv ℝ e x (√(D (e x)) • fderiv ℝ e.symm (e x) y) = y
    rw [map_smul, inv_smul_smul₀ hp, ← ContinuousLinearMap.comp_apply, h2]
    rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse' _ _ hf hb, rfl, rfl⟩

private lemma lower (S : E d ≃L[ℝ] E d) {L : ℝ} (hL : 0 < L)
    (hb : ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L) (v : E d) :
    (L ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ⟪(S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†) v, v⟫ := by
  let T := (S : E d →L[ℝ] E d)†
  let B := (S.symm : E d →L[ℝ] E d)†
  have h : B (T v) = v := by
    apply ext_inner_left ℝ
    intro z
    unfold B T
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp
  have hn : ‖B‖ ≤ L := (ContinuousLinearMap.adjoint.norm_map _).le.trans hb
  have hv : ‖v‖ ≤ L * ‖T v‖ := calc
    _ = ‖B (T v)‖ := by rw [h]
    _ ≤ _ := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hv 2

private lemma bounded_factors (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hD : ContDiffOn ℝ 2 (D ∘ e) (cap n r)) (hp : ∀ x ∈ cap n r, 0 < D (e x)) :
    ∃ L > (0 : ℝ), ∀ x ∈ cap n r, ‖forward e D x‖ ≤ L ∧ ‖backward e D x‖ ≤ L := by
  have h := hD.continuousOn.sqrt
  have hf : ContinuousOn (forward e D) (cap n r) :=
    h.smul (((hi.continuous_fderiv (by norm_num)).comp he.continuous).continuousOn)
  have hb : ContinuousOn (backward e D) (cap n r) :=
    (h.inv₀ (fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')).smul
      (he.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨L, hL⟩ := (cap_compact _ _).exists_bound_of_continuousOn hf
  obtain ⟨M, hM⟩ := (cap_compact _ _).exists_bound_of_continuousOn hb
  exact ⟨max 1 (max L M), one_pos.trans_le (le_max_left _ _), fun x hx =>
    ⟨(hL x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Continuous differentiability on a closed cap gives a square-root modulus there. -/
public lemma modulus {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E d → V} (hf : ContDiffOn ℝ 1 f (cap n r)) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖f x - f y‖ ≤ K * √(dist y x) := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by norm_num) (cap_convex n r) (cap_compact n r)
  refine ⟨K * √(2 * r), by positivity, ?_⟩
  intro x hx y hy
  have he := hK.dist_le_mul x hx y hy
  rw [dist_eq_norm (f x), dist_comm x y] at he
  have hb : dist y x ≤ 2 * r := by
    rw [dist_eq_norm]; linarith [norm_sub_le y x, hx.1, hy.1]
  apply he.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    calc
      _ = √(dist y x) * √(dist y x) := (Real.mul_self_sqrt dist_nonneg).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))
    K.coe_nonneg

/-- On a closed cap, a scalar diffusion positive there in `C³` coordinates with `C³` inverse
and `C²` in those coordinates gives a `C²` matrix field with a uniform square-root modulus,
uniformly bounded invertible factors and a uniform ellipticity lower bound. -/
public theorem matrix_bounds (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hD : ContDiffOn ℝ 2 (D ∘ e) (cap n r)) (hp : ∀ x ∈ cap n r, 0 < D (e x)) :
    ContDiffOn ℝ 2 (matrix e D) (cap n r) ∧
    ∃ L α K : ℝ, 0 < L ∧ 0 < α ∧ 0 ≤ K ∧
      (∀ x ∈ cap n r, ∃ S : E d ≃L[ℝ] E d, ‖(S : E d →L[ℝ] E d)‖ ≤ L ∧
        ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L ∧
          matrix e D x = (S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)) ∧
      (∀ x ∈ cap n r, ∀ v, α * ‖v‖ ^ 2 ≤ ⟪matrix e D x v, v⟫) ∧
      ∀ x ∈ cap n r, ∀ y ∈ cap n r, ‖matrix e D x - matrix e D y‖ ≤ K * √(dist y x) := by
  obtain ⟨L, hL, h⟩ := bounded_factors he hi hD hp
  have hs := matrix_smooth he hi hD
  obtain ⟨K, hK, hk⟩ := modulus (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨hs, L, (L ^ 2)⁻¹, K, hL, by positivity, hK, ?_, ?_, hk⟩
  · intro x hx
    obtain ⟨S, hf, hb⟩ := invertible he hi (hp x hx)
    exact ⟨S, by rw [hf]; exact (h x hx).1, by rw [hb]; exact (h x hx).2,
      by rw [hf, factorization (hp x hx)]⟩
  · intro x hx v
    obtain ⟨S, hf, hb⟩ := invertible he hi (hp x hx)
    rw [factorization (hp x hx), ← hf]
    exact lower S hL (by rw [hb]; exact (h x hx).2) v

variable {U : Set (E d)} {u : Jet d} {b : E d → ℝ}

/-- A closed cap is monotone in its radius for a fixed normal. -/
public lemma cap_mono {s t : ℝ} (h : s ≤ t) (n : E d) : cap n s ⊆ cap n t :=
  fun _ hx => ⟨hx.1.trans h, hx.2⟩

private lemma scalar_gradient (hd : 0 < d) (hn : n = 0 ∨ ‖n‖ = 1) (hr : 0 < r)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hD : ContDiffOn ℝ 2 (D ∘ e) (cap n r)) (hp : ∀ x ∈ cap n r, 0 < D (e x)) :
    ∃ s C : ℝ, 0 < s ∧ s ≤ r ∧ 0 < C ∧ ∀ (U : Set (E d)) (u : Jet d) (b : E d → ℝ) (M : ℝ),
      IsOpen U → IsCompact (closure U) → u ∈ zeroTrace U → 0 ≤ M →
      (∀ x, ‖x‖ < r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫)) →
      AEStronglyMeasurable b (volume.restrict U) → (∀ᵐ x ∂volume.restrict U, ‖b x‖ ≤ M) →
      (∀ z ∈ zeroTrace U, (∫ y, ⟪matrix e D y (u.snd y), z.snd y⟫) = ∫ y, b y * z.fst y) →
      ∃ g : E d → E d, (∀ᵐ x, x ∈ cap n s → u.snd x = g x) ∧
        (∀ x ∈ cap n s, ‖g x‖ ≤ C * (‖u.snd‖ + M)) ∧
        ∀ x ∈ cap n s, ∀ y ∈ cap n s, ‖g x - g y‖ ≤ C * (‖u.snd‖ + M) * √(dist x y) := by
  obtain ⟨hB, L, α, K, hL, hα, hK, hS, hell, hmod⟩ := matrix_bounds he hi hD hp
  obtain ⟨R, hR, h⟩ := gradient_estimate hd n hn hL hα hK
  let t := min R (r / 2)
  have ht : 0 < t := lt_min hR (half_pos hr)
  have ht' : 2 * t ≤ r := by linarith [show t ≤ r / 2 from min_le_right _ _]
  have hsub := cap_mono ht' n
  obtain ⟨C, hC, hest⟩ := h t ⟨ht, min_le_left _ _⟩
  refine ⟨t / 8, C, by positivity, by linarith, hC, ?_⟩
  intro U u b M ho hc hu hM hU hb hm heq
  obtain ⟨g, hg, hbn, hgn⟩ := hest U u (matrix e D) b (fun _ => 0) M ho hc hu hM
    (fun x hx => hU x (hx.trans_le ht')) (fun x hx => hS x (hsub hx))
    (fun x hx => hell x (hsub hx)) (hB.continuousOn.mono hsub)
    (fun x hx y hy => hmod x (hsub hx) y (hsub hy)) hb hm continuousOn_const
    (by intro x _ y _; rw [sub_zero, norm_zero]; positivity)
    (by
      intro z hz
      simp only [sub_zero]
      exact heq z (graph_mono (fun x (hx : x ∈ patch n (2 * t)) =>
        (hU x (hx.1.trans_le ht')).mpr hx.2) hz))
  exact ⟨g, hg, fun x hx => (hbn x hx).1, hgn⟩

/-- On a ball or a flat half-ball of positive radius `r` in positive dimension, take a
zero or unit inward normal, a `C³` chart with `C³` inverse, and scalar diffusion positive and
`C²` in those coordinates on the closed cap. A measurable scalar load bounded almost everywhere
by `M ≥ 0` on a bounded open set agreeing with the prescribed side in the ball gives the following
local regularity of any zero-trace variational solution for `matrix e D`: on a smaller patch
its value and gradient have representatives with `C¹` value up to the face, zero flat trace,
and a gradient bound and square-root modulus controlled by `C (‖u.snd‖ + M)`. -/
public theorem scalar_patch (hd : 0 < d) (hn : n = 0 ∨ ‖n‖ = 1) (hr : 0 < r)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hD : ContDiffOn ℝ 2 (D ∘ e) (cap n r)) (hp : ∀ x ∈ cap n r, 0 < D (e x)) :
    ∃ s C : ℝ, 0 < s ∧ s ≤ r ∧ 0 < C ∧ ∀ (U : Set (E d)) (u : Jet d) (b : E d → ℝ) (M : ℝ),
      IsOpen U → IsCompact (closure U) → u ∈ zeroTrace U → 0 ≤ M →
      (∀ x, ‖x‖ < r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫)) →
      AEStronglyMeasurable b (volume.restrict U) → (∀ᵐ x ∂volume.restrict U, ‖b x‖ ≤ M) →
      (∀ z ∈ zeroTrace U, (∫ y, ⟪matrix e D y (u.snd y), z.snd y⟫) = ∫ y, b y * z.fst y) →
      ∃ (v : E d → ℝ) (g : E d → E d), (⇑u.fst =ᵐ[volume] v) ∧
        (∀ᵐ x, x ∈ cap n s → u.snd x = g x) ∧ ContDiffOn ℝ 1 v (closure (patch n s)) ∧
        (∀ x ∈ closure (patch n s), HasGradientWithinAt v (g x) (closure (patch n s)) x) ∧
        (n ≠ 0 → ∀ x ∈ ball 0 s, ⟪n, x⟫ = 0 → v x = 0) ∧
        (∀ x ∈ cap n s, ‖g x‖ ≤ C * (‖u.snd‖ + M)) ∧
        ∀ x ∈ cap n s, ∀ y ∈ cap n s, ‖g x - g y‖ ≤ C * (‖u.snd‖ + M) * √(dist x y) := by
  obtain ⟨t, C, ht, htr, hC, h⟩ := scalar_gradient hd hn hr he hi hD hp
  refine ⟨t / 4, C, by positivity, by linarith, hC, ?_⟩
  intro U u b M ho hc hu hM hU hb hm heq
  obtain ⟨g, ha, hbn, hgn⟩ := h U u b M ho hc hu hM hU hb hm heq
  obtain ⟨v, hv, _, hz, h1, hgrad⟩ := value_on_patch ht (by positivity) hu
    (fun x hx => hU x (hx.trans_le htr)) (continuous_of_modulus hgn) hbn ha
  have hsub := cap_mono (by linarith : t / 4 ≤ t) n
  exact ⟨v, g, hv, ha.mono (fun _ h hx => h (hsub hx)), h1, hgrad,
    fun h x hx => hz h x (ball_subset_ball (by linarith : t / 4 ≤ t / 2) hx),
    fun x hx => hbn _ (hsub hx), fun x hx y hy => hgn _ (hsub hx) _ (hsub hy)⟩

private lemma cap_maps {Ω : Set (E d)} {R : ℝ} (hR : r < R)
    (h : ∀ y, ‖y‖ < R → (e y ∈ Ω ↔ n = 0 ∨ 0 < ⟪n, y⟫)) :
    MapsTo e (cap n r) (closure Ω) := by
  intro y hy
  have hyR := hy.1.trans_lt hR
  by_cases hn : n = 0
  · exact subset_closure ((h y hyR).mpr (Or.inl hn))
  let z := fun t : ℝ => y + t • n
  have ht : Tendsto z (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto ((e.continuous.tendsto y).comp ht)
  filter_upwards [self_mem_nhdsWithin, ht.norm.eventually (gt_mem_nhds hyR)] with t ht' ht''
  apply (h _ ht'').mpr
  right
  change 0 < ⟪n, y + t • n⟫
  rw [inner_add_right, real_inner_smul_right]
  exact add_pos_of_nonneg_of_pos hy.2 (mul_pos ht' (real_inner_self_pos.mpr hn))

private lemma unit_face {Ω : Set (E d)} {p : E d} {ρ : E d → ℝ}
    (hρ : ContDiffAt ℝ 3 ρ p) (h0 : ρ p = 0) (hgrad : gradient ρ p ≠ 0)
    (hΩ : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) :
    ∃ (m : E d) (e : E d ≃ₜ E d), ‖m‖ = 1 ∧ e 0 = p ∧ ContDiff ℝ 3 e ∧
      ContDiff ℝ 3 e.symm ∧ MeasurePreserving e volume volume ∧
      ∀ᶠ y in 𝓝 0, e y ∈ Ω ↔ 0 < ⟪m, y⟫ := by
  obtain ⟨n, e, hn, he, hs, hi, hm, hflat⟩ := Boundary.flatten hρ h0 hgrad
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖n‖⁻¹ • n, e, ?_, he, hs, hi, hm, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · have ht : Tendsto e (𝓝 0) (𝓝 p) := he ▸ e.continuous.tendsto 0
    filter_upwards [ht.eventually hΩ, hflat] with y hy hy'
    rw [hy, hy', real_inner_smul_left, mul_pos_iff_of_pos_left (inv_pos.mpr hp)]

/-- Around each closure point of an open set admitting local `C³` defining functions with
nonvanishing gradient on the boundary, there is a volume-preserving global `C³` chart with
`C³` inverse. The chart sends zero to the point, identifies the open set locally with a full
ball or the side of a unit normal, and maps the corresponding closed cap into the closure. -/
public theorem coordinates {Ω : Set (E d)} (ho : IsOpen Ω)
    (hb : ∀ x ∈ frontier Ω, ∃ ρ : E d → ℝ, ContDiffAt ℝ 3 ρ x ∧ ρ x = 0 ∧
      gradient ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) {p : E d} (hp : p ∈ closure Ω) :
    ∃ (n : E d) (e : E d ≃ₜ E d) (r : ℝ), (n = 0 ∨ ‖n‖ = 1) ∧ e 0 = p ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ MeasurePreserving e volume volume ∧ 0 < r ∧
      (∀ y, ‖y‖ < r → (e y ∈ Ω ↔ n = 0 ∨ 0 < ⟪n, y⟫)) ∧ MapsTo e (cap n r) (closure Ω) := by
  suffices hc : ∃ (n : E d) (e : E d ≃ₜ E d), (n = 0 ∨ ‖n‖ = 1) ∧ e 0 = p ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ MeasurePreserving e volume volume ∧
      ∀ᶠ y in 𝓝 0, e y ∈ Ω ↔ n = 0 ∨ 0 < ⟪n, y⟫ by
    obtain ⟨m, f, hn, he, hs, hi, hm, h⟩ := hc
    obtain ⟨R, hr, hh⟩ := Metric.eventually_nhds_iff_ball.mp h
    have heq := fun y (hy : ‖y‖ < R) => hh y (mem_ball_zero_iff.mpr hy)
    exact ⟨m, f, R / 2, hn, he, hs, hi, hm, half_pos hr,
      fun y hy => heq y (hy.trans (half_lt_self hr)), cap_maps (half_lt_self hr) heq⟩
  by_cases h : p ∈ Ω
  · refine ⟨0, Homeomorph.addRight p, Or.inl rfl, zero_add _, contDiff_id.add contDiff_const,
      contDiff_id.sub contDiff_const, measurePreserving_add_right volume p, ?_⟩
    have ht : Tendsto (fun y => y + p) (𝓝 0) (𝓝 p) := by
      have hh : Continuous fun y : E d => y + p := by fun_prop
      simpa using hh.tendsto 0
    filter_upwards [ht.eventually (ho.mem_nhds h)] with y hy using iff_of_true hy (Or.inl rfl)
  · have hfront : p ∈ frontier Ω := by
      rw [frontier, ho.interior_eq]
      exact ⟨hp, h⟩
    obtain ⟨ρ, hρ, h0, hg, hΩ⟩ := hb p hfront
    obtain ⟨m, f, hm, he, hs, hi, hmp, hf⟩ := unit_face hρ h0 hg hΩ
    have hn : m ≠ 0 := norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero)
    exact ⟨m, f, Or.inr hm, he, hs, hi, hmp, by simpa [hn] using hf⟩

end MathlibExt.Analysis.PDE.DirichletRegularity.Scalar
