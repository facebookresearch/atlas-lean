/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Geometry/Manifold/GroupLieAlgebra.lean` (Mathlib):
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sébastien Gouëzel
-/

module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

/-!
# Left-invariant Riemannian metrics on Lie groups

Let `G` be a Hausdorff Lie group (`[LieGroup I ∞ G]`) modelled on a finite-dimensional real
normed space `E`, so that its tangent space at `1` is `E`. For every inner product on `E` this file
constructs a left-invariant Riemannian metric on `G` with that inner product at `1`, shows that
each left-invariant metric is one of these, and characterizes the right-invariant ones.

* `Bundle.ContMDiffRiemannianMetric.IsLeftInvariant g` and `IsRightInvariant g`: the left
  translations `y ↦ a * y` (respectively the right translations `y ↦ y * a`) preserve `g`.
* `Bundle.ContMDiffRiemannianMetric.leftInvariant I G B hsymm hpos`: for a symmetric, positive
  definite bilinear form `B` on `E`, the smooth Riemannian metric pairing tangent vectors `v` and
  `w` at `x` to `B (dL_{x⁻¹} v) (dL_{x⁻¹} w)`, where `L_{x⁻¹}` is left translation by `x⁻¹`
  (`leftInvariant_inner_apply`). It is left-invariant (`isLeftInvariant_leftInvariant`) and equals
  `B` at `1` (`leftInvariant_inner_one`).
* `Bundle.ContMDiffRiemannianMetric.IsLeftInvariant.inner_eq`, `inner_eq_leftInvariant` and
  `exists_eq_leftInvariant`: the inner product of a left-invariant metric `g` at `x` is its inner
  product at `1` applied to the vectors moved to `1` by `dL_{x⁻¹}`; hence `g` is
  `leftInvariant I G B hsymm hpos` for `B` its inner product at `1`.
* `Bundle.ContMDiffRiemannianMetric.isRightInvariant_leftInvariant_iff`: the metric
  `leftInvariant I G B hsymm hpos` is also right-invariant if and only if `B` is invariant under the
  differentials at `1` of the conjugations `y ↦ a * y * a⁻¹`, i.e. under the adjoint action.
* `contMDiff_mfderiv_mul_left_inv_apply`: moving the values of a smooth vector field `X` to `1`,
  `x ↦ dL_{x⁻¹} (X x)`, gives a smooth map `G → E`. The proof is adapted from Mathlib's proof that
  left-invariant vector fields are smooth (`contMDiff_mulInvariantVectorField`): it uses the
  tangent map of the multiplication `G × G → G`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 3 (invariant metrics on Lie groups): the existence and uniqueness of
  left-invariant metrics with a given inner product at the identity, and the characterization of
  bi-invariant metrics among them by the adjoint action.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Function Filter

open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-! ### Translating vector fields back to the identity -/

/-- If `X` is a smooth vector field on a Lie group, then moving `X x` back to the identity by the
differential of left translation by `x⁻¹` gives a smooth map `G → E`. -/
theorem contMDiff_mfderiv_mul_left_inv_apply {X : (x : G) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I G))) :
    ContMDiff I 𝓘(ℝ, E) ∞ fun x ↦ (mfderiv I I (x⁻¹ * ·) x (X x) : E) := by
  let F₁ : G → TangentBundle I G × TangentBundle I G :=
    fun x ↦ (TotalSpace.mk' E x⁻¹ 0, TotalSpace.mk' E x (X x))
  have S₁ : ContMDiff I (I.tangent.prod I.tangent) ∞ F₁ :=
    ((contMDiff_zeroSection ℝ (TangentSpace I : G → Type _)).comp (contMDiff_inv I ∞)).prodMk hX
  have S₂ : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have S₃ : ContMDiff (I.prod I).tangent I.tangent ∞
      (tangentMap (I.prod I) I (fun p : G × G ↦ p.1 * p.2)) :=
    (contMDiff_mul I ∞).contMDiff_tangentMap (by simp)
  have S := (S₃.comp S₂).comp S₁
  have hS (x : G) : ((tangentMap (I.prod I) I (fun p : G × G ↦ p.1 * p.2)) ∘
      (equivTangentBundleProd I G I G).symm ∘ F₁) x =
      TotalSpace.mk' E (x⁻¹ * x) (mfderiv I I (x⁻¹ * ·) x (X x)) := by
    change TotalSpace.mk' E (x⁻¹ * x)
      (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (x⁻¹, x)
        (show TangentSpace (I.prod I) ((x⁻¹, x) : G × G) from ((0 : E), (X x : E)))) = _
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    change TotalSpace.mk' E _
      (mfderiv I I (fun z ↦ z * x) x⁻¹ 0 + mfderiv I I (fun z ↦ x⁻¹ * z) x (X x)) = _
    rw [map_zero, zero_add]
  have hfun : ((tangentMap (I.prod I) I (fun p : G × G ↦ p.1 * p.2)) ∘
      (equivTangentBundleProd I G I G).symm) ∘ F₁ =
      fun x ↦ TotalSpace.mk' E (x⁻¹ * x) (mfderiv I I (x⁻¹ * ·) x (X x)) := funext hS
  rw [hfun] at S
  intro x₀
  have h := S x₀
  rw [contMDiffAt_totalSpace_iff] at h
  refine h.2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  change _ = tangentCoordChange I (x⁻¹ * x) (x₀⁻¹ * x₀) (x⁻¹ * x)
    (mfderiv I I (x⁻¹ * ·) x (X x))
  rw [show tangentCoordChange I (x⁻¹ * x) (x₀⁻¹ * x₀) (x⁻¹ * x) =
      tangentCoordChange I (1 : G) 1 1 by simp only [inv_mul_cancel]]
  exact (tangentCoordChange_self (I := I) (mem_extChartAt_source (1 : G))).symm

private theorem mdiffAt_mulLeft (a x : G) : MDifferentiableAt I I (a * ·) x :=
  contMDiff_mul_left.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)

private theorem mdiffAt_mulRight (a x : G) : MDifferentiableAt I I (· * a) x :=
  contMDiff_mul_right.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)

omit [Group G] [LieGroup I ∞ G] in
/-- Equal maps have equal differentials, as maps to the model space. -/
private theorem mfderiv_congr_fun {f g : G → G} (h : f = g) (x : G) (v : TangentSpace I x) :
    (mfderiv I I f x v : E) = mfderiv I I g x v := by
  subst h
  rfl

/-- The differential of a composite of two left translations. -/
private theorem mfderiv_mul_left_mfderiv_mul_left (a b x : G) (v : TangentSpace I x) :
    mfderiv I I (b * ·) (a * x) (mfderiv I I (a * ·) x v) = mfderiv I I ((b * a) * ·) x v := by
  rw [← mfderiv_comp_apply x (mdiffAt_mulLeft b (a * x)) (mdiffAt_mulLeft a x)]
  exact mfderiv_congr_fun (funext fun y ↦ (mul_assoc b a y).symm) x v

omit [LieGroup I ∞ G] in
/-- The differential of left translation by `1`. -/
private theorem mfderiv_one_mul (x : G) (v : TangentSpace I x) :
    mfderiv I I ((1 : G) * ·) x v = v := by
  have h : ((1 : G) * ·) = id := funext one_mul
  rw [h, mfderiv_id]
  rfl

omit [LieGroup I ∞ G] in
/-- The differential at `1` of left translation by `1⁻¹`. -/
private theorem mfderiv_inv_one_mul (v : TangentSpace I (1 : G)) :
    mfderiv I I ((1 : G)⁻¹ * ·) 1 v = v := by
  exact (mfderiv_congr_fun (f := ((1 : G)⁻¹ * ·)) (g := ((1 : G) * ·)) (by rw [inv_one]) 1 v).trans
    (mfderiv_one_mul 1 v)

/-- The differential at `x` of left translation by `x⁻¹` is injective. -/
private theorem injective_mfderiv_mul_left_inv (x : G) :
    Injective (mfderiv I I (x⁻¹ * ·) x) := by
  intro v w h
  have h' := congrArg (mfderiv I I (x * ·) (x⁻¹ * x)) h
  rw [mfderiv_mul_left_mfderiv_mul_left, mfderiv_mul_left_mfderiv_mul_left] at h'
  have e (u : TangentSpace I x) : (mfderiv I I (x * x⁻¹ * ·) x u : E) = u :=
    (mfderiv_congr_fun (f := (x * x⁻¹ * ·)) (g := ((1 : G) * ·)) (funext fun y ↦ by simp) x u).trans
      (mfderiv_one_mul x u)
  exact (e v).symm.trans (h'.trans (e w))

namespace Bundle.ContMDiffRiemannianMetric

/-! ### Invariant metrics -/

/-- A Riemannian metric on a Lie group is left-invariant if every left translation
`y ↦ a * y` preserves it. -/
def IsLeftInvariant (g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)) :
    Prop :=
  ∀ (a x : G) (v w : TangentSpace I x),
    g.inner (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g.inner x v w

/-- A Riemannian metric on a Lie group is right-invariant if every right translation
`y ↦ y * a` preserves it. -/
def IsRightInvariant (g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)) :
    Prop :=
  ∀ (a x : G) (v w : TangentSpace I x),
    g.inner (x * a) (mfderiv I I (· * a) x v) (mfderiv I I (· * a) x w) = g.inner x v w

/-- The inner product of a left-invariant metric at `x` is its inner product at `1` applied to the
vectors moved back to `1` by the differential of left translation by `x⁻¹`. -/
theorem IsLeftInvariant.inner_eq
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : g.IsLeftInvariant) (x : G) (v w : TangentSpace I x) :
    g.inner x v w = g.inner 1 (mfderiv I I (x⁻¹ * ·) x v) (mfderiv I I (x⁻¹ * ·) x w) := by
  have key (p : G) (hp : p = 1) (v' w' : TangentSpace I p) :
      g.inner p v' w' = g.inner 1 v' w' := by
    subst hp
    rfl
  rw [← hg x⁻¹ x v w, key _ (inv_mul_cancel x)]

variable [T2Space G] [FiniteDimensional ℝ E]

/-- The pointwise bilinear form of the left-invariant metric with inner product `B` at `1`. -/
private def leftInvariantForm (B : LinearMap.BilinForm ℝ E) (x : G) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  B.compl₁₂ (mfderiv I I (x⁻¹ * ·) x).toLinearMap (mfderiv I I (x⁻¹ * ·) x).toLinearMap

variable (I G) in
/-- The left-invariant Riemannian metric on a Lie group `G` whose inner product at `1` is a given
symmetric, positive definite bilinear form `B` on the tangent space `E`: it pairs tangent vectors
`v` and `w` at `x` to `B (dL_{x⁻¹} v) (dL_{x⁻¹} w)`, where `L_{x⁻¹}` is left translation by
`x⁻¹`. -/
@[no_expose] def leftInvariant (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  .ofContMDiffPairing (leftInvariantForm B) (fun x v w ↦ hsymm _ _)
    (fun x v hv ↦ hpos _ fun h ↦ hv (injective_mfderiv_mul_left_inv x (by rw [map_zero]; exact h)))
    (fun X Y ↦ by
      let Bc : E →L[ℝ] E →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
      have hX := contMDiff_mfderiv_mul_left_inv_apply X.contMDiff
      have hY := contMDiff_mfderiv_mul_left_inv_apply Y.contMDiff
      exact (Bc.contMDiff.comp hX).clm_apply hY)

variable (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v)
  (hpos : ∀ v, v ≠ 0 → 0 < B v v)

/-- The metric `leftInvariant I G B hsymm hpos` pairs tangent vectors `v` and `w` at `x` to
`B (dL_{x⁻¹} v) (dL_{x⁻¹} w)`. -/
theorem leftInvariant_inner_apply (x : G) (v w : TangentSpace I x) :
    (leftInvariant I G B hsymm hpos).inner x v w =
      B (mfderiv I I (x⁻¹ * ·) x v) (mfderiv I I (x⁻¹ * ·) x w) := by
  unfold leftInvariant
  exact ofContMDiffPairing_inner_apply _ _ _ _ x v w

/-- At the identity, the metric `leftInvariant I G B hsymm hpos` is `B`. -/
theorem leftInvariant_inner_one (v w : TangentSpace I (1 : G)) :
    (leftInvariant I G B hsymm hpos).inner 1 v w = B v w := by
  rw [leftInvariant_inner_apply]
  exact congrArg₂ (fun a b ↦ B a b) (mfderiv_inv_one_mul v) (mfderiv_inv_one_mul w)

/-- The metric `leftInvariant I G B hsymm hpos` is left-invariant. -/
theorem isLeftInvariant_leftInvariant :
    (leftInvariant I G B hsymm hpos).IsLeftInvariant := by
  intro a x v w
  rw [leftInvariant_inner_apply, leftInvariant_inner_apply, mfderiv_mul_left_mfderiv_mul_left,
    mfderiv_mul_left_mfderiv_mul_left]
  have e (u : TangentSpace I x) : (mfderiv I I ((a * x)⁻¹ * a * ·) x u : E) =
      mfderiv I I (x⁻¹ * ·) x u :=
    mfderiv_congr_fun (funext fun y ↦ by simp) x u
  exact congrArg₂ (fun p q ↦ B p q) (e v) (e w)

/-- A left-invariant metric whose inner product at `1` is `B` has the same inner products as
`leftInvariant I G B hsymm hpos`. -/
theorem IsLeftInvariant.inner_eq_leftInvariant
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : g.IsLeftInvariant) (hB : ∀ u w : TangentSpace I (1 : G), g.inner 1 u w = B u w)
    (x : G) (v w : TangentSpace I x) :
    g.inner x v w = (leftInvariant I G B hsymm hpos).inner x v w :=
  (hg.inner_eq x v w).trans ((hB _ _).trans (leftInvariant_inner_apply _ _ _ x v w).symm)

/-- Every left-invariant metric is `leftInvariant I G B hsymm hpos`, for `B` its inner product
at `1`. -/
theorem IsLeftInvariant.exists_eq_leftInvariant
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : g.IsLeftInvariant) :
    ∃ (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ v w, B v w = B w v)
      (hpos : ∀ v, v ≠ 0 → 0 < B v v), g = leftInvariant I G B hsymm hpos := by
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := g.inner (1 : G)
  let B := (ContinuousLinearMap.coeLM ℝ) ∘ₗ (Bc : E →ₗ[ℝ] E →L[ℝ] ℝ)
  have hs : ∀ v w, B v w = B w v := fun v w ↦ g.symm 1 v w
  have hp : ∀ v, v ≠ 0 → 0 < B v v := fun v hv ↦ g.pos 1 v hv
  refine ⟨B, hs, hp, ?_⟩
  have h := fun x v w ↦ hg.inner_eq_leftInvariant B hs hp (fun u w ↦ rfl) x v w
  generalize hL : leftInvariant I G B hs hp = g' at h ⊢
  cases g
  cases g'
  simp only [mk.injEq]
  funext x
  ext v w
  exact h x v w

/-! ### Right-invariance and the adjoint action -/

/-- The metric `leftInvariant I G B hsymm hpos` is also right-invariant if and only if `B` is
invariant under the differentials at `1` of the conjugations `y ↦ a * y * a⁻¹`. -/
theorem isRightInvariant_leftInvariant_iff :
    (leftInvariant I G B hsymm hpos).IsRightInvariant ↔
      ∀ (a : G) (u w : TangentSpace I (1 : G)),
        B (mfderiv I I (fun y ↦ a * y * a⁻¹) 1 u) (mfderiv I I (fun y ↦ a * y * a⁻¹) 1 w) =
          B u w := by
  have hconj (a x : G) : MDifferentiableAt I I (fun y ↦ a * y * a⁻¹) x :=
    (contMDiff_mul_right.comp contMDiff_mul_left).contMDiffAt.mdifferentiableAt (n := ∞)
      (by simp)
  constructor
  · intro hR a u w
    have e (u : TangentSpace I (1 : G)) :
        (mfderiv I I ((1 * a⁻¹)⁻¹ * ·) (1 * a⁻¹) (mfderiv I I (· * a⁻¹) 1 u) : E) =
          mfderiv I I (fun y ↦ a * y * a⁻¹) 1 u := by
      rw [← mfderiv_comp_apply (1 : G) (mdiffAt_mulLeft _ _) (mdiffAt_mulRight _ _)]
      exact mfderiv_congr_fun (funext fun y ↦ by simp [mul_assoc]) 1 u
    have h := hR a⁻¹ 1 u w
    rw [leftInvariant_inner_apply, leftInvariant_inner_one] at h
    exact (congrArg₂ (fun p q ↦ B p q) (e u) (e w)).symm.trans h
  · intro hAd a x v w
    have key (p : G) (hp : p = 1) (v' w' : TangentSpace I p) :
        B (mfderiv I I (fun y ↦ a⁻¹ * y * a⁻¹⁻¹) p v')
          (mfderiv I I (fun y ↦ a⁻¹ * y * a⁻¹⁻¹) p w') = B v' w' := by
      subst hp
      exact hAd a⁻¹ v' w'
    have e (u : TangentSpace I x) :
        (mfderiv I I ((x * a)⁻¹ * ·) (x * a) (mfderiv I I (· * a) x u) : E) =
          mfderiv I I (fun y ↦ a⁻¹ * y * a⁻¹⁻¹) (x⁻¹ * x) (mfderiv I I (x⁻¹ * ·) x u) := by
      rw [← mfderiv_comp_apply x (mdiffAt_mulLeft _ _) (mdiffAt_mulRight _ _),
        ← mfderiv_comp_apply x (hconj _ _) (mdiffAt_mulLeft _ _)]
      exact mfderiv_congr_fun (funext fun y ↦ by simp [mul_assoc]) x u
    rw [leftInvariant_inner_apply, leftInvariant_inner_apply]
    exact (congrArg₂ (fun p q ↦ B p q) (e v) (e w)).trans (key _ (inv_mul_cancel x) _ _)

end Bundle.ContMDiffRiemannianMetric
