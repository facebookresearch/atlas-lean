/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSaturation
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.StableBundleModuli

@[expose] public section

/-!
# Subsheaves and endomorphisms of stable bundles

On a smooth integral proper curve over a field, a vector bundle of smaller positive rank that embeds
in a stable bundle has strictly smaller slope, and every nonzero endomorphism of a stable bundle is
an isomorphism.
-/

namespace MathlibExt.AlgebraicGeometry.StableBundleModuli.Internal

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CoherentClosure
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open WantedExt.AlgebraicGeometry.HermitianModels (finite_sections_of_isVectorBundle)

universe u

-- A vector bundle is coherent.
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.bundleCoh
    {X : Scheme.{u}} {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) : Coh E :=
  ⟨(isQuasicoherent_iff E).mp (vb_isQuasicoherent hE),
    fun _ hU ↦ finite_sections_of_isVectorBundle hE hU⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProperCurve f]
  [SmoothOfRelativeDimension 1 f] [IsIntegral X]

-- A vector bundle of smaller positive rank that embeds in a stable bundle has strictly smaller
-- slope.
private theorem IsStable.slope_lt_of_mono {E : X.Modules} {r : ℕ}
    {hE : IsVectorBundle E r} {hr : 0 < r}
    (h : IsStable f E r hE hr) {I : X.Modules} {t : ℕ} (hI : IsVectorBundle I t) (ht : 0 < t)
    (htr : t < r) (i : I ⟶ E) [Mono i] : slope f I t hI ht < slope f E r hE hr := by
  have hX : topologicalKrullDim X ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨t', J, ι, κ, hι, hκ, -, -, hI', hJ, hq⟩ :=
    exists_saturation f hX hE (bundleCoh hE) (bundleCoh hI) i
  obtain rfl : t = t' := vb_rank_unique hI hI'
  refine lt_of_le_of_lt ?_ (h t ht htr J κ hκ hJ hq)
  have hd : bundleDegree f I t hI ≤ bundleDegree f J t hJ := bundleDegree_le_of_mono f hI hJ ι
  unfold CurveVectorBundles.slope
  gcongr

-- **Endomorphisms of stable bundles.** Every nonzero endomorphism of a stable bundle on a smooth
-- integral proper curve over a field is an isomorphism.
private theorem IsStable.isIso_of_ne_zero {E : X.Modules} {r : ℕ}
    {hE : IsVectorBundle E r} {hr : 0 < r}
    (h : IsStable f E r hE hr) (φ : E ⟶ E) (hφ : φ ≠ 0) : IsIso φ := by
  have hX : topologicalKrullDim X ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hK : Coh (kernel φ) := Coh.kernel φ (bundleCoh hE) (bundleCoh hE)
  let q := cokernel.π (kernel.ι φ)
  let j : cokernel (kernel.ι φ) ⟶ E := cokernel.desc _ φ (kernel.condition φ)
  have hqj : q ≫ j = φ := cokernel.π_desc _ _ _
  have hj : Mono j := inferInstanceAs (Mono (Abelian.factorThruCoimage φ))
  have hC : Coh (cokernel (kernel.ι φ)) := Coh.cokernel _ hK (bundleCoh hE)
  obtain ⟨s, hs⟩ := exists_isVectorBundle_of_mono f hX hE hK (kernel.ι φ)
  obtain ⟨t, ht⟩ := exists_isVectorBundle_of_mono f hX hE hC j
  let S : ShortComplex X.Modules := .mk (kernel.ι φ) q (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hrk : r = s + t := rank_eq_add_of_shortExact S hS hs hE ht
  have hdeg := bundleDegree_shortExact f S hS hrk hs hE ht
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact absurd (by rw [← hqj, (isZero_of_isVectorBundle_zero ht).eq_of_src j 0, comp_zero]) hφ
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have : Mono φ := Preadditive.mono_of_kernel_zero
      ((isZero_of_isVectorBundle_zero hs).eq_of_src _ _)
    exact isIso_of_mono_of_bundleDegree_eq f hE hE φ le_rfl
  · have h1 := IsStable.slope_lt_of_mono f h hs hs0 (by omega) (kernel.ι φ)
    have h2 := IsStable.slope_lt_of_mono f h ht ht0 (by omega) j
    exfalso
    unfold CurveVectorBundles.slope at h1 h2
    rw [div_lt_div_iff₀ (by exact_mod_cast hs0) (by exact_mod_cast hr)] at h1
    rw [div_lt_div_iff₀ (by exact_mod_cast ht0) (by exact_mod_cast hr)] at h2
    have h3 : (bundleDegree f E r hE : ℚ) = bundleDegree f (kernel φ) s hs +
        bundleDegree f (cokernel (kernel.ι φ)) t ht := by exact_mod_cast hdeg
    have h4 : (r : ℚ) = s + t := by exact_mod_cast hrk
    rw [h3, h4] at h1 h2
    linarith

omit [IsProperCurve f] [SmoothOfRelativeDimension 1 f] [IsIntegral X] in
-- The functions on a nonempty affine open subset of a scheme locally of finite type over an
-- algebraically closed field have an evaluation homomorphism to the field.
private theorem exists_evaluation [IsAlgClosed k] [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) (hne : Nonempty U) :
    ∃ ev : Γ(X, U) →+* k, ∀ c, ev ((@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c) = c := by
  let := f.sectionsAlgebra U
  have : Nonempty (U : Scheme.{u}) := hne
  have hnt : Nontrivial Γ(X, U) := inferInstance
  have hft : Algebra.FiniteType k Γ(X, U) := by
    have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top _) hU le_top
    have h2 : ((Scheme.ΓSpecIso (.of k)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
    exact h1.comp h2
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, U)
  let := Ideal.Quotient.field m
  have hq : Algebra.FiniteType k (Γ(X, U) ⧸ m) :=
    hft.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have hfin : Module.Finite k (Γ(X, U) ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  have hint : Algebra.IsIntegral k (Γ(X, U) ⧸ m) := Algebra.IsIntegral.of_finite k _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, U) ⧸ m)
  let e := RingEquiv.ofBijective (algebraMap k (Γ(X, U) ⧸ m)) hb
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk m), fun c ↦ e.symm_apply_apply c⟩

/-- **Stable bundles are simple.** On a smooth integral proper curve over an algebraically closed
field, every endomorphism of a stable bundle is multiplication by a constant. -/
theorem _root_.MathlibExt.AlgebraicGeometry.StableBundleModuli.IsStable.exists_forall_app_eq_smul
    [IsAlgClosed k] {E : X.Modules} {r : ℕ}
    {hE : IsVectorBundle E r} {hr : 0 < r} (h : IsStable f E r hE hr) (φ : E ⟶ E) :
    ∃ c : k, ∀ (U : X.Opens) (s : Γ(E, U)),
      φ.app U s = (@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c • s := by
  classical
  obtain ⟨V, hxV, _, hV⟩ := hE.exists_basis (genericPoint X)
  obtain ⟨U, hU, hxU, hUV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hxV
  have hU : IsAffineOpen U := hU
  have : LocallyOfFiniteType f := inferInstance
  obtain ⟨b, -⟩ := hV U hUV
  obtain ⟨ev, hev⟩ := exists_evaluation f hU ⟨⟨_, hxU⟩⟩
  let A := LinearMap.toMatrix b b (appLin φ U)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (A.map ev).charpoly (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast hr.ne')
  refine ⟨c, ?_⟩
  let σ : E ⟶ E := (SchemeModuleLinear.baseScalar k (Over.mk f) c).asHom.app E
  have hσ : ∀ (W : X.Opens) (s : Γ(E, W)),
      σ.app W s = (@algebraMap k Γ(X, W) _ _ (f.sectionsAlgebra W)) c • s := fun _ _ ↦ rfl
  by_cases hψ : φ - σ = 0
  · intro W s
    rw [sub_eq_zero.mp hψ, hσ]
  · exfalso
    have hiso := IsStable.isIso_of_ne_zero f h (φ - σ) hψ
    let e := (asIso (φ - σ))
    have hbij : Function.Bijective (appLin (φ - σ) U) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨e.inv.app U, fun s ↦ ?_, fun s ↦ ?_⟩
      · exact congr($(congrArg (fun χ ↦ Scheme.Modules.Hom.app χ U) e.hom_inv_id) s)
      · exact congr($(congrArg (fun χ ↦ Scheme.Modules.Hom.app χ U) e.inv_hom_id) s)
    have hu := (LinearEquiv.ofBijective _ hbij).isUnit_det b b
    have hM : LinearMap.toMatrix b b (appLin (φ - σ) U) =
        A - Matrix.scalar (Fin r) ((@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c) := by
      have h1 : appLin (φ - σ) U =
          appLin φ U - (@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c • LinearMap.id := by
        ext s
        change (φ - σ).app U s = φ.app U s - (@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c • s
        rw [Scheme.Modules.Hom.sub_app, ← hσ]
        rfl
      rw [h1, map_sub, map_smul, LinearMap.toMatrix_id]
      simp [A, Matrix.smul_one_eq_diagonal]
    have h0 : ev (LinearMap.toMatrix b b (appLin (φ - σ) U)).det = 0 := by
      have h2 : ev.mapMatrix
          (Matrix.scalar (Fin r) ((@algebraMap k Γ(X, U) _ _ (f.sectionsAlgebra U)) c)) =
          Matrix.scalar (Fin r) c := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, hev]
      have h3 : (Matrix.scalar (Fin r) c - A.map ev).det = 0 := by
        rw [← Matrix.eval_charpoly]
        exact hc
      rw [hM, RingHom.map_det, map_sub, h2, RingHom.mapMatrix_apply, ← neg_sub, Matrix.det_neg, h3,
        mul_zero]
    exact (hu.map ev).ne_zero h0

end MathlibExt.AlgebraicGeometry.StableBundleModuli.Internal
