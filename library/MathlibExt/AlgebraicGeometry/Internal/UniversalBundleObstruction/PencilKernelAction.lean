/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilIterate

@[expose] public noncomputable section

/-!
# The cyclic action on the kernel bundle
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.StableBundleModuli

open MathlibExt.AlgebraicGeometry.PrimeToEllAlterations (genericFieldMap)

universe u
variable {k : Type u} [Field k] {C B : Over (Spec (.of k))} {n r : ℕ} {ζ : k}

-- If the `n`-th iterate of `σ` is the identity, so is that of the induced map on the product.
theorem period_product (C : Over (Spec (.of k))) (σ : B ⟶ B) (h : iterHom σ n = 𝟙 B) :
    iterHom (prod.map (𝟙 C) σ).left n = 𝟙 _ := by
  rw [← iterHom_left, iterHom_prodMap, h, prod.map_id_id, Over.id_left]

private theorem constant_base (C B : Over (Spec (.of k))) (a : k) :
    onProduct C B (globalScalarMap B.hom a) = constantSec C B a := by
  have h := congrArg Scheme.Hom.appTop ((Over.w (prod.snd : prod C B ⟶ B)).trans
    (Over.w (prod.fst : prod C B ⟶ C)).symm)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of k)).inv a)

variable {M N : C.left.Modules} (F : Five M N) (D : Params B) [NeZero n]
  (σ : B ⟶ B) (hu : IsUnit D.u) (hfix : σ.left.appTop D.u = D.u)
  (hscale : σ.left.appTop D.z = globalScalarMap B.hom ζ * D.z)

include hfix hscale in
private theorem rescale (hz : ζ ^ n = 1) :
    let q := (prod.fst : prod C B ⟶ C).left
    familyMap (C := C) F (D.comp σ) n ζ ≫ (targetShift n ((Scheme.Modules.pullback q).obj N)
      (hu.map (onProduct C B))).hom =
      (sourceShift n ((Scheme.Modules.pullback q).obj M) (hu.map (onProduct C B))).hom ≫
        familyMap (C := C) F D n ζ := by
  intro q
  have hz' : constantSec C B ζ ^ n = 1 := by rw [← map_pow, hz, map_one]
  unfold familyMap
  simp only [Params.comp, hfix, hscale, map_mul, constant_base]
  exact cycle_pencil (F.pull q) hz' (onProduct C B D.u) (onProduct C B D.z)

include hfix hscale hu in
-- The symmetry of the kernel family with the required scalar iterate.
theorem kernel_symmetry [IsIntegral (prod C B).left] (hz : ζ ^ n = 1) (hσ : iterHom σ n = 𝟙 _)
    [Epi (familyMap (C := C) F D n ζ)] (hk : IsVectorBundle (kernel (familyMap (C :=
      C) F D n ζ)) r) :
    let E := kernel (familyMap (C := C) F D n ζ)
    ∃ e : familyPullback C B B E σ ≅ E, ∀ (W : (prod C B).left.Opens)
      (hW : (prod.map (𝟙 C) σ).left ⁻¹ᵁ W = W) (x : Γ(E, W)),
      (semilinearSection (prod.map (𝟙 C) σ).left e.hom W hW)^[n] x =
        onOpen (onProduct C B D.u) W • x := by
  intro E
  let p := familyMap (C := C) F D n ζ
  let t := (prod.map (𝟙 C) σ).left
  let q := (prod.fst : prod C B ⟶ C).left
  have ht : t ≫ q = q := by unfold t q; rw [← Over.comp_left, prod.map_fst, Category.comp_id]
  let e := overComparison t ht
  let a := pullCopies t (e.app M) (Fin n ⊕ Fin n) ≪≫ sourceShift n _ (hu.map (onProduct C B))
  let b := pullCopies t (e.app N) (Fin n) ≪≫ targetShift n _ (hu.map (onProduct C B))
  have hs : (Scheme.Modules.pullback t).map p ≫ b.hom = a.hom ≫ p := by
    have h1 := family_square (C := C) F D n ζ σ ht
    have h2 := rescale (C := C) F D σ hu hfix hscale hz
    dsimp only [a, b, Iso.trans_hom]
    erw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  let α := kernelComparison t p p a b hs hk hk
  refine ⟨α, fun W hW x ↦ ?_⟩
  have hi : α.hom ≫ kernel.ι p = (Scheme.Modules.pullback t).map (kernel.ι p) ≫ a.hom :=
    kernelComparison_ι t p p a b hs hk hk
  have hu' : t.appTop (onProduct C B D.u) = onProduct C B D.u := by
    rw [show t = (prod.map (𝟙 C) σ).left from rfl, comp_onProduct, hfix]
  apply SectionExt.injective_app_of_mono (kernel.ι p) W
  rw [Scheme.Modules.Hom.app_smul]
  exact (semi_square_pow (kernel.ι p) hi hW n x).trans
    (source_period t q ht M (period_product C σ hσ) (hu.map (onProduct C B)) hu' W hW _)

-- Functoriality of the map induced on rational functions at invariant opens.
theorem generic_action {X : Scheme.{u}} [IsIntegral X] (t : X ⟶ X)
    (h : ∀ U : X.Opens, Nonempty U → genImage t ∈ U) (W : X.Opens) (hW : t ⁻¹ᵁ W = W)
    (hη : genericPoint X ∈ W) (a : Γ(X, W)) :
    genericFieldMap t (genImage_eq t h) (X.presheaf.germ W _ hη a) =
      X.presheaf.germ W _ hη (sectionMap t W hW a) := by
  rw [genericFieldMap_germ]
  change _ = X.presheaf.germ W _ hη (X.presheaf.map (eqToHom hW.symm).op (t.app W a))
  rw [TopCat.Presheaf.germ_res_apply]

omit [NeZero n] in
-- A non-norm on a parameter scheme remains a non-norm of global functions on the product when the
-- curve has a rational point.
theorem noNorm_product [IsIntegral (prod C B).left] (x0 : 𝟙_ (Over (Spec (.of k))) ⟶ C)
    (h : ∀ W : (prod C B).left.Opens, Nonempty W → genImage (prod.map (𝟙 C) σ).left ∈ W)
    (a : Γ(B.left, ⊤)) (hn : ∀ g : Γ(B.left, ⊤), ∏ i ∈ Finset.range n, σ.left.appTop^[i] g ≠ a)
    (v : Γ((prod C B).left, ⊤)) :
    ∏ i ∈ Finset.range n, (genericFieldMap (prod.map (𝟙 C) σ).left (genImage_eq _ h))^[i]
      ((prod C B).left.presheaf.germ ⊤ (genericPoint _) trivial v) ≠
      (prod C B).left.presheaf.germ ⊤ (genericPoint _) trivial (onProduct C B a) := by
  let X := (prod C B).left
  let t := (prod.map (𝟙 C) σ).left
  let j : B ⟶ prod C B := prod.lift (toUnit B ≫ x0) (𝟙 _)
  have hj : j ≫ prod.map (𝟙 C) σ = σ ≫ j := by
    refine prod.hom_ext ?_ ?_
    · simp only [j, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
      rw [← Category.assoc, Subsingleton.elim (σ ≫ toUnit B) (toUnit _)]
    · simp [j]
  have gj := congrArg Scheme.Hom.appTop (congrArg Over.Hom.left hj)
  simp only [Over.comp_left, Scheme.Hom.comp_appTop] at gj
  have he (m : ℕ) : (genericFieldMap t (genImage_eq t h))^[m]
      (X.presheaf.germ ⊤ (genericPoint _) trivial v) =
      X.presheaf.germ ⊤ (genericPoint _) trivial (t.appTop^[m] v) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact genericFieldMap_germ t (genImage_eq t h) trivial _
  have hgj (m : ℕ) : j.left.appTop (t.appTop^[m] v) = σ.left.appTop^[m] (j.left.appTop v) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact ConcreteCategory.congr_hom gj _
  have hjs : j.left.appTop (onProduct C B a) = a := by
    have h1 := congrArg Scheme.Hom.appTop (congrArg Over.Hom.left
      (show j ≫ prod.snd = 𝟙 B from prod.lift_snd _ _))
    rw [Over.comp_left, Scheme.Hom.comp_appTop, Over.id_left, Scheme.Hom.id_appTop] at h1
    exact (ConcreteCategory.congr_hom h1 a).trans rfl
  intro hg
  apply hn (j.left.appTop v)
  simp only [← hgj, ← map_prod]
  rw [← hjs]
  apply congrArg j.left.appTop
  apply X.germToFunctionField_injective ⊤
  rw [map_prod]
  exact (Finset.prod_congr rfl fun i _ ↦ (he i).symm).trans hg

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
