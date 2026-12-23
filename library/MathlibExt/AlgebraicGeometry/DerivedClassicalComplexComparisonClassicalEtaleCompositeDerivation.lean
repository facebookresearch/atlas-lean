/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/Abelian/GrothendieckCategory/EnoughInjectives.lean` (Mathlib):
Copyright (c) 2025 Joël Riou. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import MathlibExt.Algebra.Category.ModuleCat.RingHomInduction.Adjunction
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
import MathlibExt.Algebra.Homology.ShortComplex.KernelSequence

/-!
# The composite of derived étale inverse images is a derived inverse image

For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z`, the comparison
`etaleCompositeDerivedComparison`, built from the counits of the derived inverse images of
complexes of étale modules along `g` and `f`, makes their composite a total left derived functor
of the inverse image along `f ≫ g`: this is `classical_etale_composite_derivation`.

The proof computes derived inverse images on the complexes whose fibre at every geometric point
is K-projective. Every complex has a functorial resolution by such a complex, and inverse images
preserve these complexes and the quasi-isomorphisms between them.

## References

The comparison is defined in `MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence`, which
cites:

* [The Stacks project authors, *The Stacks Project* (Tags 03G8, 06YY and 0D6D)][stacks-project]
  (not read; unverified)
-/

open CategoryTheory Limits Opposite HomologicalComplex

set_option backward.isDefEq.respectTransparency false

universe w u

noncomputable section

/-! ### Resolutions by cells -/

section Cells

variable {A : Type*} [Category* A] [Abelian A]

/-- The inclusion of `Z`, placed in degree `n + 1`, into the complex `Z = Z` in degrees `n`
and `n + 1`. -/
private def cell (Z : A) (n : ℤ) :
    (single A (.up ℤ) (n + 1)).obj Z ⟶
      double (𝟙 Z) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) :=
  mkHomFromSingle (doubleXIso₁ _ _ (by lia)).inv (fun k _ ↦ by
    rw [double_d_eq_zero₀ _ _ _ _ (by lia), comp_zero])

/-- A morphism from `Z = Z` to a complex commutes with the differential. -/
private lemma double_comm {Z : A} {n : ℤ} {K : CochainComplex A ℤ}
    (l : double (𝟙 Z) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) ⟶ K) :
    ((doubleXIso₀ _ _).inv ≫ l.f n) ≫ K.d n (n + 1) =
      (doubleXIso₁ _ _ (by lia)).inv ≫ l.f (n + 1) := by
  simp [double_d (𝟙 Z) _ (show n ≠ n + 1 by lia)]

/-- The right lifting property against the cell of `Z` in degree `n`, in terms of morphisms
from `Z`: a cocycle `a` of the source whose image is the differential of `b` is the differential
of some lift of `b`. -/
private lemma hasLiftingProperty_cell_iff {X Y : CochainComplex A ℤ} (q : X ⟶ Y) (Z : A) (n : ℤ) :
    HasLiftingProperty (cell Z n) q ↔
      ∀ (a : Z ⟶ X.X (n + 1)) (_ : a ≫ X.d (n + 1) (n + 1 + 1) = 0) (b : Z ⟶ Y.X n)
        (_ : b ≫ Y.d n (n + 1) = a ≫ q.f (n + 1)),
        ∃ c : Z ⟶ X.X n, c ≫ X.d n (n + 1) = a ∧ c ≫ q.f n = b := by
  refine ⟨fun h a ha b hab ↦ ?_, fun h ↦ ⟨fun {t s} sq ↦ ?_⟩⟩
  · let t : (single A (.up ℤ) (n + 1)).obj Z ⟶ X :=
      mkHomFromSingle a (by rintro _ rfl; exact ha)
    let s : double (𝟙 Z) (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) ⟶ Y :=
      mkHomFromDouble _ (by lia) b (b ≫ Y.d _ _) (by simp) (by simp)
    have sq : CommSq t (cell Z n) q s := ⟨by
      ext
      simp [t, s, cell, hab]⟩
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := h.sq_hasLift sq
    refine ⟨(doubleXIso₀ _ _).inv ≫ l.f n, ?_, ?_⟩
    · rw [double_comm]
      simpa [t, cell] using congr($(hl₁).f (n + 1))
    · simp [← comp_f, hl₂, s]
  · have hs := double_comm s
    have hsq := congr($(sq.w).f (n + 1))
    simp only [comp_f, cell, mkHomFromSingle_f, Category.assoc] at hsq
    obtain ⟨c, hc₁, hc₂⟩ := h ((singleObjXSelf _ _ _).inv ≫ t.f (n + 1)) (by simp)
      ((doubleXIso₀ _ _).inv ≫ s.f n) (by rw [hs, Category.assoc, hsq, Iso.inv_hom_id_assoc])
    refine ⟨⟨mkHomFromDouble _ (by lia) c (c ≫ X.d _ _) (by simp) (by simp), ?_, ?_⟩⟩
    · ext
      simp [cell, hc₁]
    · ext
      · simp [hc₂]
      · rw [← cancel_epi (doubleXIso₁ (𝟙 Z) _ (show n ≠ n + 1 by lia)).inv, ← hs, ← hc₂]
        simp

omit [Abelian A] in
/-- A morphism through which every morphism from a separating family factors is an epimorphism. -/
private lemma epi_of_separating {ι : Type*} {G : ι → A}
    (hG : ObjectProperty.IsSeparating (.ofObj G)) {U V : A} (f : U ⟶ V)
    (hf : ∀ i (v : G i ⟶ V), ∃ u, u ≫ f = v) : Epi f where
  left_cancellation g₁ g₂ hg := hG _ _ (by
    rintro _ ⟨i⟩ v
    obtain ⟨u, rfl⟩ := hf i v
    simp [hg])

/-- A complex is acyclic when every cocycle on an object of a separating family is a coboundary. -/
private lemma acyclic_of_separating {ι : Type*} {G : ι → A}
    (hG : ObjectProperty.IsSeparating (.ofObj G)) (K : CochainComplex A ℤ)
    (hK : ∀ i n (z : G i ⟶ K.X (n + 1)), z ≫ K.d (n + 1) (n + 1 + 1) = 0 →
      ∃ w, w ≫ K.d n (n + 1) = z) : K.Acyclic := by
  intro m
  obtain ⟨n, rfl⟩ : ∃ n, n + 1 = m := ⟨m - 1, by lia⟩
  rw [exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
    ShortComplex.exact_iff_epi_kernel_lift]
  refine epi_of_separating hG _ (fun i v ↦ ?_)
  obtain ⟨w, hw⟩ := hK i n (v ≫ kernel.ι _) (by
    rw [Category.assoc]
    exact (v ≫= kernel.condition _).trans comp_zero)
  exact ⟨w, by rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, ← hw]; rfl⟩

/-- A morphism of complexes with the right lifting property against the cells of a separating
family is a quasi-isomorphism. -/
private lemma quasiIso_of_rlp_cell {ι : Type*} {G : ι → A}
    (hG : ObjectProperty.IsSeparating (.ofObj G)) {X Y : CochainComplex A ℤ} (q : X ⟶ Y)
    (hq : ∀ i n, HasLiftingProperty (cell (G i) n) q) : QuasiIso q := by
  simp only [hasLiftingProperty_cell_iff] at hq
  have : Epi q := epi_of_epi_f _ (fun n ↦ epi_of_separating hG _ (fun i v ↦ by
    obtain ⟨a, ha, ha'⟩ := hq i (n + 1) 0 (by simp) (v ≫ Y.d n (n + 1)) (by simp)
    obtain ⟨c, _, hc⟩ := hq i n a ha v ha'.symm
    exact ⟨c, hc⟩))
  rw [quasiIso_iff_acyclic_kernel]
  refine acyclic_of_separating hG _ (fun i n z hz ↦ ?_)
  obtain ⟨c, hc, hc'⟩ := hq i n (z ≫ (kernel.ι q).f (n + 1)) (by simp [reassoc_of% hz]) 0
    (by simp [← comp_f])
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _ (kernelIsKernel q)
    (eval A (.up ℤ) n)) c hc'
  replace hu : u ≫ (kernel.ι q).f n = c := hu
  exact ⟨u, by rw [← cancel_mono ((kernel.ι q).f (n + 1)), ← hc, ← hu]; simp⟩

private instance instMonoCell (Z : A) (n : ℤ) : Mono (cell Z n) := by
  refine mono_of_mono_f _ (fun k ↦ ?_)
  by_cases hk : k = n + 1
  · subst hk
    rw [cell, mkHomFromSingle_f]
    infer_instance
  · exact (isZero_single_obj_X _ _ _ _ hk).mono _

/-- The cells of a family of objects. -/
private abbrev cells {ι : Type*} (G : ι → A) : MorphismProperty (CochainComplex A ℤ) :=
  .ofHoms (fun p : ι × ℤ ↦ cell (G p.1) p.2)

/-- The cells of a small family in a Grothendieck abelian category permit the small object
argument. -/
private lemma hasSmallObjectArgument_cells [IsGrothendieckAbelian.{w} A] {ι : Type*} [Small.{w} ι]
    (G : ι → A) : MorphismProperty.HasSmallObjectArgument.{w} (cells G) := by
  let S (p : ι × ℤ) := (single A (.up ℤ) (p.2 + 1)).obj (G p.1)
  obtain ⟨κ, hκ', hκ⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Σ p, Subobject (S p))
  have : Fact κ.IsRegular := ⟨hκ'⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  have hcells : cells G ≤ .monomorphisms _ := by
    rintro _ _ _ ⟨p⟩
    exact inferInstanceAs (Mono (cell _ _))
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A B X Y} i hi f hf := by
        let hf' : (MorphismProperty.monomorphisms _).TransfiniteCompositionOfShape κ.ord.ToType f :=
          { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
            map_mem j hj := by
              have := (hf.attachCells j hj).pushouts_coproducts
              simp only [MorphismProperty.ofHoms_homFamily] at this
              refine (?_ : _ ≤ MorphismProperty.monomorphisms _) _ this
              simp only [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
              exact hcells }
        have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
        obtain ⟨p⟩ := hi
        exact IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono (Y := hf'.F) (κ := κ)
          (hκ.of_injective (Sigma.mk (β := fun p ↦ Subobject (S p)) p) sigma_mk_injective) }⟩

open scoped ZeroObject in
/-- In a Grothendieck abelian category, complexes have functorial resolutions which are cofibrant
with respect to the cells of a small separating family. -/
private lemma exists_functorial_resolution [IsGrothendieckAbelian.{w} A] {ι : Type*} [Small.{w} ι]
    {G : ι → A} (hG : ObjectProperty.IsSeparating (.ofObj G)) :
    ∃ (ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (p : ρ ⟶ 𝟭 _), ∀ K,
      QuasiIso (p.app K) ∧ (cells G).rlp.llp (0 : 0 ⟶ ρ.obj K) := by
  have := hasSmallObjectArgument_cells.{w} G
  let T : CochainComplex A ℤ ⥤ Arrow (CochainComplex A ℤ) :=
    { obj K := Arrow.mk (0 : 0 ⟶ K)
      map f := Arrow.homMk 0 f }
  let d := MorphismProperty.functorialFactorizationData (cells G).rlp.llp (cells G).rlp
  refine ⟨T ⋙ d.Z, Functor.whiskerLeft T d.p, fun K ↦ ⟨?_, ?_⟩⟩
  · exact quasiIso_of_rlp_cell hG _ (fun i n ↦ d.hp (T.obj K) _ ⟨(i, n)⟩)
  · rw [show (0 : 0 ⟶ (T ⋙ d.Z).obj K) = d.i.app (T.obj K) from
      (isZero_zero (CochainComplex A ℤ)).eq_of_src _ _]
    exact d.hi _

end Cells

/-! ### K-projective complexes and left adjoint functors -/

section KProjective

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]

/-- Every complex is a degreewise epimorphic image of a contractible complex. -/
private lemma exists_contractible_cover (N : CochainComplex B ℤ) :
    ∃ (M : CochainComplex B ℤ) (π : M ⟶ N),
      (∀ n, Epi (π.f n)) ∧ Nonempty (Homotopy (𝟙 M) 0) := by
  let e : N⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧ ≅ N := (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by lia)).app N
  refine ⟨_, (CochainComplex.mappingCone.triangle (𝟙 (N⟦(-1 : ℤ)⟧))).mor₃ ≫ e.hom, fun n ↦ ?_,
    ⟨CochainComplex.mappingCone.homotopyToZeroOfId _⟩⟩
  have := CochainComplex.mappingCone.inl_v_triangle_mor₃_f (𝟙 (N⟦(-1 : ℤ)⟧)) (n + 1) n (by lia)
  have : Epi ((CochainComplex.mappingCone.triangle (𝟙 (N⟦(-1 : ℤ)⟧))).mor₃.f n) :=
    epi_of_epi_fac this
  rw [comp_f]
  infer_instance

/-- On a projective object, every cocycle of an acyclic complex is a coboundary. -/
private lemma exists_lift_of_acyclic {K : CochainComplex B ℤ} (hK : K.Acyclic) {Q : B}
    [Projective Q] {n m k : ℤ} (hnm : n + 1 = m) (hmk : m + 1 = k) (a : Q ⟶ K.X m)
    (ha : a ≫ K.d m k = 0) : ∃ b, b ≫ K.d n m = a := by
  have := hK m
  rw [exactAt_iff' _ n m k (by simp [← hnm]) (by simp [hmk])] at this
  exact ⟨this.liftFromProjective a ha, this.liftFromProjective_comp a ha⟩

/-- Projective objects lift against a degreewise epimorphism of acyclic complexes in the sense of
`hasLiftingProperty_cell_iff`. -/
private lemma exists_lift_of_projective {M N : CochainComplex B ℤ} (π : M ⟶ N)
    [∀ n, Epi (π.f n)] (hM : M.Acyclic) (hN : N.Acyclic) {Q : B} [Projective Q] {n : ℤ}
    (a : Q ⟶ M.X (n + 1)) (ha : a ≫ M.d (n + 1) (n + 1 + 1) = 0) (b : Q ⟶ N.X n)
    (hab : b ≫ N.d n (n + 1) = a ≫ π.f (n + 1)) :
    ∃ c : Q ⟶ M.X n, c ≫ M.d n (n + 1) = a ∧ c ≫ π.f n = b := by
  obtain ⟨m, hm⟩ := exists_lift_of_acyclic hM rfl rfl a ha
  obtain ⟨e, he⟩ := exists_lift_of_acyclic hN (sub_add_cancel n 1) rfl (b - m ≫ π.f n)
    (by simp [hab, reassoc_of% hm])
  refine ⟨m + Projective.factorThru e (π.f (n - 1)) ≫ M.d (n - 1) n, by simp [hm], ?_⟩
  rw [Preadditive.add_comp, Category.assoc, ← π.comm, Projective.factorThru_comp_assoc, he]
  simp

/-- The adjunction induced on cochain complexes by an adjunction between additive functors. -/
private def complexAdjunction {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive] (adj : F ⊣ R) :
    F.mapHomologicalComplex (.up ℤ) ⊣ R.mapHomologicalComplex (.up ℤ) where
  unit := { app K := { f n := adj.unit.app (K.X n) } }
  counit := { app K := { f n := adj.counit.app (K.X n) } }

open scoped ZeroObject in
/-- A left adjoint functor which takes a family of objects to projective objects takes complexes
that are cofibrant with respect to the cells of this family to K-projective complexes. -/
private lemma isKProjective_of_llp {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive]
    (adj : F ⊣ R) {ι : Type*} {G : ι → A} (hG : ∀ i, Projective (F.obj (G i)))
    {P : CochainComplex A ℤ} (hP : (cells G).rlp.llp (0 : 0 ⟶ P)) :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (.up ℤ)).obj P) where
  nonempty_homotopy_zero {N} f hN := by
    obtain ⟨M, π, hπ, ⟨hM⟩⟩ := exists_contractible_cover N
    have hπ' : (cells G).rlp ((R.mapHomologicalComplex (.up ℤ)).map π) := by
      rintro _ _ _ ⟨i, n⟩
      refine (hasLiftingProperty_cell_iff _ _ _).2 (fun a ha b hab ↦ ?_)
      dsimp at a ha b hab ⊢
      obtain ⟨a, rfl⟩ := (adj.homEquiv _ _).surjective a
      obtain ⟨b, rfl⟩ := (adj.homEquiv _ _).surjective b
      simp only [← adj.homEquiv_naturality_right, EmbeddingLike.apply_eq_iff_eq] at ha hab
      obtain ⟨c, hc, hc'⟩ := exists_lift_of_projective π (acyclic_of_homotopy_id_zero hM) hN a
        ((adj.homEquiv _ _).injective (ha.trans (by
          rw [adj.homEquiv_unit, R.map_zero, comp_zero]))) b hab
      exact ⟨adj.homEquiv _ _ c, by rw [← adj.homEquiv_naturality_right, hc],
        by rw [← adj.homEquiv_naturality_right, hc']⟩
    have := hP _ hπ'
    have sq : CommSq (0 : 0 ⟶ (R.mapHomologicalComplex (.up ℤ)).obj M) (0 : 0 ⟶ P)
      ((R.mapHomologicalComplex (.up ℤ)).map π) ((complexAdjunction adj).homEquiv _ _ f) :=
      ⟨by simp⟩
    have hl := congr(((complexAdjunction adj).homEquiv _ _).symm $(sq.fac_right))
    rw [Adjunction.homEquiv_naturality_right_symm, Equiv.symm_apply_apply] at hl
    exact ⟨(Homotopy.ofEq (by rw [Category.id_comp, hl])).trans
      (((hM.compRight π).compLeft (((complexAdjunction adj).homEquiv _ _).symm sq.lift)).trans
        (.ofEq (by simp)))⟩

/-- A left adjoint of an exact functor preserves K-projective complexes. -/
private lemma isKProjective_map_of_adjunction {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive]
    [R.PreservesHomology] (adj : F ⊣ R) (K : CochainComplex A ℤ) [K.IsKProjective] :
    CochainComplex.IsKProjective ((F.mapHomologicalComplex (.up ℤ)).obj K) where
  nonempty_homotopy_zero {N} f hN := by
    let adj' := complexAdjunction adj
    obtain ⟨H⟩ := CochainComplex.IsKProjective.nonempty_homotopy_zero (adj'.homEquiv _ _ f)
      (fun n ↦ (hN n).map R)
    exact ⟨(Homotopy.ofEq (((adj'.homEquiv _ _).symm_apply_apply f).symm.trans
      (adj'.homEquiv_counit _ _ _))).trans
      (((F.mapHomotopy H).compRight (adj'.counit.app N)).trans (.ofEq (by simp)))⟩

end KProjective

/-! ### Derivability structures from functorial left resolutions -/

section Derivability

variable {C : Type*} [Category* C] (W : MorphismProperty C) (P : ObjectProperty C)

/-- The inclusion of a full subcategory as a localizer morphism. -/
private abbrev inclusionLocalizer : LocalizerMorphism (W.inverseImage P.ι) W where
  functor := P.ι
  map := le_rfl

/-- Functorial left resolutions by objects of a full subcategory make its inclusion a left
derivability structure. -/
private lemma isLeftDerivabilityStructure_inclusion [W.IsMultiplicative]
    [W.HasTwoOutOfThreeProperty] (ρ : C ⥤ C) (p : ρ ⟶ 𝟭 C) (hp : ∀ X, W (p.app X))
    (hρ : ∀ X, P (ρ.obj X)) : (inclusionLocalizer W P).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
  let i : 𝟭 Cᵒᵖ ⟶ (P.lift ρ hρ).op ⋙ (inclusionLocalizer W P).op.functor :=
    { app X := (p.app X.unop).op
      naturality _ _ f := Quiver.Hom.unop_inj (p.naturality f.unop).symm }
  have : (inclusionLocalizer W P).op.functor.Full := inferInstanceAs P.ι.op.Full
  have : (inclusionLocalizer W P).op.functor.Faithful := inferInstanceAs P.ι.op.Faithful
  exact LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions _ i
    (fun X ↦ hp X.unop) rfl

end Derivability

/-! ### Fibres of sheaves of modules at a point of a site -/

section Fibers

variable {C : Type*} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
  (Φ : GrothendieckTopology.Point.{u} J)

/-- The fibre at a point of a site of a sheaf of rings. -/
private abbrev fiberRing : RingCat.{u} := Φ.presheafFiber.obj R.obj

/-- The skyscraper presheaf of abelian groups with value a module over the fibre of a sheaf
of rings. -/
private def skyscraperAb (N : ModuleCat.{u} (fiberRing R Φ)) : Cᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (Φ.fiber.obj U.unop → N)
  map f := AddCommGrpCat.ofHom
    { toFun s y := s (Φ.fiber.map f.unop y)
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- Sections of the sheaf of rings act on the skyscraper presheaf through their germs. -/
private instance instModuleSkyscraperAb (N : ModuleCat.{u} (fiberRing R Φ)) (U : Cᵒᵖ) :
    Module (R.obj.obj U) ((skyscraperAb R Φ N).obj U) :=
  letI (x : Φ.fiber.obj U.unop) : Module (R.obj.obj U) N :=
    Module.compHom N (Φ.toPresheafFiber U.unop x R.obj).hom
  inferInstanceAs (Module (R.obj.obj U) (Φ.fiber.obj U.unop → N))

private lemma isSheaf_skyscraperAb (N : ModuleCat.{u} (fiberRing R Φ)) :
    Presheaf.IsSheaf J (skyscraperAb R Φ N) := by
  let ev (U : Cᵒᵖ) (x : Φ.fiber.obj U.unop) :
      (skyscraperAb R Φ N).obj U ⟶ AddCommGrpCat.of N :=
    AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ ↦ N) x)
  let α : skyscraperAb R Φ N ⟶ Φ.skyscraperPresheaf (AddCommGrpCat.of N) :=
    { app U := Pi.lift (ev U)
      naturality U V f := Pi.hom_ext _ _ (fun y ↦ by
        simp
        rfl) }
  have (U : Cᵒᵖ) : IsIso (α.app U) := by
    let c := AddCommGrpCat.HasLimit.productLimitCone
      (fun _ : Φ.fiber.obj U.unop ↦ AddCommGrpCat.of N)
    have : α.app U = (c.isLimit.conePointUniqueUpToIso (limit.isLimit _)).hom :=
      Pi.hom_ext _ _ (fun x ↦ (limit.lift_π _ _).trans
        (c.isLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨x⟩).symm)
    rw [this]
    exact Iso.isIso_hom _
  have := NatIso.isIso_of_isIso_app α
  exact (Presheaf.isSheaf_of_iso_iff (asIso α)).2 (Φ.isSheaf_skyscraperPresheaf _)

/-- The skyscraper sheaf of modules with value a module over the fibre of the sheaf of rings. -/
private def skyscraper : ModuleCat.{u} (fiberRing R Φ) ⥤ SheafOfModules.{u} R where
  obj N :=
    { val := PresheafOfModules.ofPresheaf (skyscraperAb R Φ N) (fun U V f r s ↦ by
        refine funext fun y ↦ ?_
        exact congr($(Φ.toPresheafFiber_w f.unop y R.obj).hom r • s (Φ.fiber.map f.unop y)).symm)
      isSheaf := isSheaf_skyscraperAb R Φ N }
  map g :=
    { val := { app U := ModuleCat.ofHom
                { toFun s x := g.hom (s x)
                  map_add' s t := funext fun x ↦ map_add g.hom (s x) (t x)
                  map_smul' r s := funext fun x ↦ map_smul g.hom _ (s x) } } }

/-- The fibre functor at a point of a site on sheaves of modules. -/
private def fiberFunctor : SheafOfModules.{u} R ⥤ ModuleCat.{u} (fiberRing R Φ) :=
  SheafOfModules.forget R ⋙ PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj ⋙
    PresheafOfModules.colimitFunctor (Φ.isColimitPresheafFiberCocone R.obj)

/-- The fibre of a sheaf of modules is the fibre of the underlying sheaf of abelian groups. -/
private def fiberFunctorCompForget :
    fiberFunctor R Φ ⋙ forget₂ (ModuleCat.{u} (fiberRing R Φ)) AddCommGrpCat ≅
      SheafOfModules.toSheaf R ⋙ Φ.sheafFiber :=
  NatIso.ofComponents (fun M ↦ Iso.refl _) (fun {M M'} f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Φ.presheafFiber_hom_ext (P := M.val.presheaf)
      (T := Φ.presheafFiber.obj M'.val.presheaf) (fun U x ↦ ?_)
    ext m
    let F := PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj
    have h := Φ.toPresheafFiber_naturality ((PresheafOfModules.toPresheaf _).map f.val) U x
    exact (PresheafOfModules.ModuleColimit.map_apply (Φ.isColimitPresheafFiberCocone R.obj)
      (colimit.isColimit (F.obj M.val).presheaf) (colimit.isColimit (F.obj M'.val).presheaf)
      (F.map f.val) (U := op (Φ.fiber.elementsMk U x)) m).trans congr($h m).symm)

/-- Compatible families of maps from the sections of `M` at the neighbourhoods of the point to `N`
are the morphisms from `M` to the skyscraper sheaf with value `N`. -/
private def toSkyscraperEquiv (M : SheafOfModules.{u} R) (N : ModuleCat.{u} (fiberRing R Φ)) :
    ((PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).obj M.val ⟶
      (PresheafOfModules.constFunctor (Φ.presheafFiberCocone R.obj)).obj N) ≃
        (M ⟶ (skyscraper R Φ).obj N) where
  toFun ψ :=
    { val := PresheafOfModules.homMk
        { app U := AddCommGrpCat.ofHom
            { toFun m x := ψ.app (op (Φ.fiber.elementsMk U.unop x)) m
              map_zero' := funext fun x ↦ map_zero (ψ.app _).hom
              map_add' m m' := funext fun x ↦ map_add (ψ.app _).hom m m' }
          naturality U V f := by
            ext m
            refine funext fun y ↦ ?_
            let g : Φ.fiber.elementsMk V.unop y ⟶
              Φ.fiber.elementsMk U.unop (Φ.fiber.map f.unop y) := Functor.Elements.homMk f.unop rfl
            exact PresheafOfModules.naturality_apply ψ g.op m }
        (fun U r m ↦ funext fun x ↦ map_smul (ψ.app (op (Φ.fiber.elementsMk U.unop x))).hom r m) }
  invFun φ := PresheafOfModules.homMk
    { app ξ := AddCommGrpCat.ofHom
        { toFun m := (φ.val.app (op ξ.unop.1) m : Φ.fiber.obj ξ.unop.1 → N) ξ.unop.2
          map_zero' := congr_fun (map_zero (φ.val.app _).hom) _
          map_add' m m' := congr_fun (map_add (φ.val.app _).hom m m') _ }
      naturality ξ ξ' f := by
        ext m
        have h := PresheafOfModules.naturality_apply φ.val f.unop.1.op m
        exact (congr_fun h ξ'.unop.2).trans
          (congrArg (φ.val.app (op ξ.unop.1) m : Φ.fiber.obj ξ.unop.1 → N) f.unop.2) }
    (fun ξ r m ↦ congr_fun (map_smul (φ.val.app (op ξ.unop.1)).hom r m) ξ.unop.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The fibre functor on sheaves of modules is left adjoint to the skyscraper functor. -/
private def fiberAdjunction : fiberFunctor R Φ ⊣ skyscraper R Φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N := ((PresheafOfModules.colimitAdjunction
        (Φ.isColimitPresheafFiberCocone R.obj)).homEquiv _ _).trans (toSkyscraperEquiv R Φ M N)
      homEquiv_naturality_left_symm f g :=
        (PresheafOfModules.colimitAdjunction _).homEquiv_naturality_left_symm
          ((PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) R.obj).map f.val)
          ((toSkyscraperEquiv R Φ _ _).symm g)
      homEquiv_naturality_right f g := congrArg (toSkyscraperEquiv R Φ _ _)
        ((PresheafOfModules.colimitAdjunction _).homEquiv_naturality_right f g) }

private instance instAdditiveSkyscraper : (skyscraper R Φ).Additive where

private instance instIsLeftAdjointFiberFunctor : (fiberFunctor R Φ).IsLeftAdjoint :=
  (fiberAdjunction R Φ).isLeftAdjoint

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private instance instAdditiveFiberFunctor : (fiberFunctor R Φ).Additive :=
  (fiberAdjunction R Φ).left_adjoint_additive

private instance instPreservesFiniteLimitsFiberFunctor :
    PreservesFiniteLimits (fiberFunctor R Φ) := by
  have : PreservesFiniteLimits (fiberFunctor R Φ ⋙ forget₂ (ModuleCat.{u} (fiberRing R Φ))
      AddCommGrpCat) := by
    have := comp_preservesFiniteLimits (SheafOfModules.toSheaf R) (Φ.sheafFiber (A := Ab.{u}))
    exact preservesFiniteLimits_of_natIso (fiberFunctorCompForget R Φ).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} (fiberRing R Φ)) AddCommGrpCat)

variable {R}

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Isomorphisms of sheaves of modules are detected on the fibres at a conservative family of
points. -/
private lemma isIso_of_fiberFunctor {κ : Type*} {Φ : κ → GrothendieckTopology.Point.{u} J}
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints) {M M' : SheafOfModules.{u} R}
    (f : M ⟶ M') (hf : ∀ i, IsIso ((fiberFunctor R (Φ i)).map f)) : IsIso f := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf R),
    (hΦ.jointlyReflectIsomorphisms Ab.{u}).isIso_iff]
  rintro ⟨_, ⟨i⟩⟩
  have := hf i
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (fiberFunctorCompForget R (Φ i))).app (Arrow.mk f))).1
      (inferInstanceAs (IsIso ((forget₂ _ AddCommGrpCat).map ((fiberFunctor R (Φ i)).map f))))

/-- Quasi-isomorphisms of complexes of sheaves of modules are detected on the fibres at a
conservative family of points. -/
private lemma quasiIso_of_fiberFunctor {κ : Type*} {Φ : κ → GrothendieckTopology.Point.{u} J}
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    {K L : CochainComplex (SheafOfModules.{u} R) ℤ} (f : K ⟶ L)
    (hf : ∀ i, QuasiIso (((fiberFunctor R (Φ i)).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso f where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine isIso_of_fiberFunctor hΦ _ (fun i ↦ ?_)
    have := (hf i).quasiIsoAt n
    rw [quasiIsoAt_iff_isIso_homologyMap] at this
    have h := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map f) (fiberFunctor R (Φ i))
    have : IsIso (((K.sc n).mapHomologyIso (fiberFunctor R (Φ i))).hom ≫
        (fiberFunctor R (Φ i)).map (HomologicalComplex.homologyMap f n)) := by
      refine h ▸ ?_
      exact IsIso.comp_isIso' this (Iso.isIso_hom _)
    exact IsIso.of_isIso_comp_left ((K.sc n).mapHomologyIso (fiberFunctor R (Φ i))).hom _

variable (R) in
/-- The free sheaf of modules generated by an object of the site. -/
private def freeSheaf (U : C) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))

/-- Morphisms from the free sheaf of modules generated by `U` are sections over `U`. -/
private def freeSheafEquiv (U : C) (M : SheafOfModules.{u} R) :
    (freeSheaf R U ⟶ M) ≃ M.val.obj (op U) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).trans
    (PresheafOfModules.freeYonedaEquiv
      (M := (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M.val))

private lemma freeSheafEquiv_comp {U : C} {M M' : SheafOfModules.{u} R} (a : freeSheaf R U ⟶ M)
    (f : M ⟶ M') : freeSheafEquiv U M' (a ≫ f) = f.val.app (op U) (freeSheafEquiv U M a) := by
  let e := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv
    ((PresheafOfModules.free R.obj).obj (yoneda.obj U))
  exact (congrArg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right a f)).trans
      (PresheafOfModules.freeYonedaEquiv_comp (e M a)
        ((PresheafOfModules.restrictScalars (𝟙 R.obj)).map f.val))

/-- The fibres of the free sheaf of modules generated by an object are projective. -/
private instance instProjectiveFiberFreeSheaf (U : C) :
    Projective ((fiberFunctor R Φ).obj (freeSheaf R U)) where
  factors {N N'} f e he := by
    rw [ModuleCat.epi_iff_surjective] at he
    let adj := fiberAdjunction R Φ
    let s : Φ.fiber.obj U → N' := freeSheafEquiv U _ (adj.homEquiv _ _ f)
    let t : Φ.fiber.obj U → N := fun x ↦ (he (s x)).choose
    refine ⟨(adj.homEquiv _ _).symm ((freeSheafEquiv U _).symm t), ?_⟩
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    apply (freeSheafEquiv U _).injective
    rw [freeSheafEquiv_comp, Equiv.apply_symm_apply]
    exact funext fun x ↦ (he (s x)).choose_spec

/-- The free sheaves of modules generated by a dense family of objects are separating. -/
private lemma isSeparating_freeSheaf {D : Type*} [Category* D] (G : D ⥤ C) [G.IsCoverDense J] :
    ObjectProperty.IsSeparating (.ofObj (fun d ↦ freeSheaf R (G.obj d))) := by
  intro M M' f g h
  ext ⟨X⟩ m
  refine Functor.IsCoverDense.ext G
    ((sheafCompose J (forget Ab.{u})).obj ((SheafOfModules.toSheaf R).obj M')) X (fun d p ↦ ?_)
  have hd := congr(freeSheafEquiv (G.obj d) M'
    $(h _ ⟨d⟩ ((freeSheafEquiv (G.obj d) M).symm (M.val.map p.op m))))
  rw [freeSheafEquiv_comp, freeSheafEquiv_comp, Equiv.apply_symm_apply] at hd
  exact (PresheafOfModules.naturality_apply f.val p.op m).symm.trans
    (hd.trans (PresheafOfModules.naturality_apply g.val p.op m))

/-- Sheaves of modules on a site with a small dense family of objects form a Grothendieck abelian
category. -/
private lemma isGrothendieckAbelian_sheafOfModules {D : Type u} [SmallCategory D] (G : D ⥤ C)
    [G.IsCoverDense J] : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) where
  locallySmall := ⟨fun M M' ↦ by
    refine small_of_injective (f := fun (a : M ⟶ M') (d : D) ↦ a.val.app (op (G.obj d)))
      (fun a b h ↦ isSeparating_freeSheaf G _ _ ?_)
    rintro _ ⟨d⟩ x
    apply (freeSheafEquiv _ _).injective
    rw [freeSheafEquiv_comp, freeSheafEquiv_comp]
    exact congr($(congr_fun h d) _)⟩
  hasFilteredColimitsOfSize := ⟨fun _ ↦ ⟨fun _ ↦ inferInstance⟩⟩
  ab5OfSize := ⟨fun K _ _ ↦
    have := HasExactColimitsOfShape.domain_of_functor K (PresheafOfModules.toPresheaf R.obj)
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K⟩
  hasSeparator :=
    have : HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) := inferInstance
    have := HasColimitsOfSize.has_colimits_of_shape (C := SheafOfModules.{u} R) (Discrete D)
    ⟨_, (isSeparating_freeSheaf G).isSeparator_coproduct⟩

end Fibers

/-! ### Fibres of inverse images -/

section Pullback

variable {C D : Type*} [Category.{u} C] [Category.{u} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K] (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  {Φ : GrothendieckTopology.Point.{u} J} {Ψ : GrothendieckTopology.Point.{u} K}
  (α : Φ.fiber ≅ F ⋙ Ψ.fiber)

/-- The map on fibres induced by a morphism of ringed sites. -/
private def fiberRingMap : fiberRing S Φ ⟶ fiberRing R Ψ :=
  Φ.presheafFiberDesc
    (fun U x ↦ φ.hom.app (op U) ≫ Ψ.toPresheafFiber (F.obj U) (α.hom.app U x) R.obj)
    (fun U V f x ↦ by
      have h : Ψ.fiber.map (F.map f) (α.hom.app U x) = α.hom.app V (Φ.fiber.map f x) :=
        congr($(α.hom.naturality f) x).symm
      rw [← h, ← Ψ.toPresheafFiber_w (F.map f)]
      exact φ.hom.naturality_assoc f.op _)

private lemma toPresheafFiber_fiberRingMap (U : C) (x : Φ.fiber.obj U) :
    Φ.toPresheafFiber U x S.obj ≫ fiberRingMap φ α =
      φ.hom.app (op U) ≫ Ψ.toPresheafFiber (F.obj U) (α.hom.app U x) R.obj :=
  Φ.toPresheafFiber_presheafFiberDesc _ _ _ _

/-- The direct image of a skyscraper sheaf of modules is a skyscraper sheaf of modules. -/
private def skyscraperCompPushforward :
    skyscraper R Ψ ⋙ SheafOfModules.pushforward.{u} φ ⟶
      ModuleCat.restrictScalars (fiberRingMap φ α).hom ⋙ skyscraper S Φ where
  app N := ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun (t : Ψ.fiber.obj (F.obj U.unop) → N) := fun x ↦ t (α.hom.app U.unop x)
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality U V f := by
        ext t
        exact funext fun x ↦ congrArg t congr($(α.hom.naturality f.unop) x).symm }
    (fun U r t ↦ funext fun x ↦ congr($(toPresheafFiber_fiberRingMap φ α U.unop x).hom r •
      (t : Ψ.fiber.obj (F.obj U.unop) → N) (α.hom.app U.unop x)).symm)⟩
  naturality _ _ _ := rfl

private instance instIsIsoSkyscraperCompPushforward : IsIso (skyscraperCompPushforward φ α) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 (fun N ↦ ?_)
  let G := SheafOfModules.toSheaf S ⋙ sheafToPresheaf _ _
  have : IsIso (G.map ((skyscraperCompPushforward φ α).app N)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 (fun U ↦ ?_)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ((α.app U.unop).toEquiv.arrowCongr (Equiv.refl N)).symm.bijective
  exact isIso_of_reflects_iso _ G

/-- The fibre of an inverse image of sheaves of modules is an extension of scalars of a fibre. -/
private def pullbackCompFiberIso [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    SheafOfModules.pullback.{u} φ ⋙ fiberFunctor R Ψ ≅
      fiberFunctor S Φ ⋙ ModuleCat.induceScalars.{u, u, u} (fiberRingMap φ α).hom :=
  Adjunction.leftAdjointUniq
    (((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).comp (fiberAdjunction R Ψ)).ofNatIsoRight
      (asIso (skyscraperCompPushforward φ α)))
    ((fiberAdjunction S Φ).comp (ModuleCat.induceRestrictScalarsAdj.{u, u, u} _))

end Pullback

/-! ### Derived inverse images of complexes of étale modules -/

section Etale

open AlgebraicGeometry MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

variable (O : ∀ X : Scheme.{u}, EtaleStructureSource X)

/-- A dense family of objects of the small étale site indexed by a small category. -/
private abbrev smallAffines (X : Scheme.{u}) : SmallModel.{u} X.AffineEtale ⥤ X.Etale :=
  (equivSmallModel.{u} X.AffineEtale).inverse ⋙ Scheme.AffineEtale.Spec X

private instance instIsCoverDenseSmallAffines (X : Scheme.{u}) :
    (smallAffines X).IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    refine X.smallEtaleTopology.superset_covering ?_
      ((Scheme.AffineEtale.Spec X).is_cover_of_isCoverDense X.smallEtaleTopology U)
    rintro V _ ⟨W, a, b, rfl⟩
    let e := (equivSmallModel.{u} X.AffineEtale).unitIso.app W
    exact ⟨⟨_, a ≫ (Scheme.AffineEtale.Spec X).map e.hom, (Scheme.AffineEtale.Spec X).map e.inv ≫ b,
      by simp [← Functor.map_comp_assoc]⟩⟩

private instance instIsGrothendieckAbelianEtaleModules (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (EtaleModules O X) :=
  isGrothendieckAbelian_sheafOfModules (smallAffines X)

/-- The complexes of étale modules whose fibre at every geometric point is K-projective. -/
private def fiberwiseKProjective (X : Scheme.{u}) :
    ObjectProperty (CochainComplex (EtaleModules O X) ℤ) := fun P ↦
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
    CochainComplex.IsKProjective (((fiberFunctor (etaleStructureRing O X)
      (Scheme.pointSmallEtale x)).mapHomologicalComplex (.up ℤ)).obj P)

/-- The inclusion of the complexes of étale modules with K-projective geometric fibres is a left
derivability structure for the quasi-isomorphisms. -/
private lemma isLeftDerivabilityStructure_etale (X : Scheme.{u}) :
    (inclusionLocalizer (quasiIso (EtaleModules O X) (.up ℤ))
      (fiberwiseKProjective O X)).IsLeftDerivabilityStructure := by
  obtain ⟨ρ, p, h⟩ := exists_functorial_resolution.{u}
    (isSeparating_freeSheaf (R := etaleStructureRing O X) (smallAffines X))
  exact isLeftDerivabilityStructure_inclusion _ _ ρ p (fun K ↦ (h K).1) (fun K Ω _ _ x ↦
    isKProjective_of_llp (fiberAdjunction _ _) (fun _ ↦ inferInstance) (h K).2)

variable {O} {X Y : Scheme.{u}} {h : X ⟶ Y} (D : EtaleRingedMapSource O h)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

variable (h) in
/-- The fibre at the image of a geometric point is the fibre of the base change. -/
private def pointFiberIso : (Scheme.pointSmallEtale (x ≫ h)).fiber ≅
    etaleBaseChange h ⋙ (Scheme.pointSmallEtale x).fiber :=
  Functor.isoWhiskerLeft (Scheme.Etale.forget Y)
    ((Over.mapPullbackAdj h).compCoyonedaIso.app (op (Over.mk x)))

/-- The map induced by a morphism of schemes on the fibres of the structure sheaves. -/
private def etaleFiberRingMap :
    fiberRing (etaleStructureRing O Y) (Scheme.pointSmallEtale (x ≫ h)) ⟶
      fiberRing (etaleStructureRing O X) (Scheme.pointSmallEtale x) :=
  letI := D.continuous
  fiberRingMap D.ringMap (pointFiberIso h x)

/-- The geometric fibre of an inverse image of étale modules is an extension of scalars of a
geometric fibre. -/
private def etalePullbackCompFiberIso :
    etaleModulePullback D ⋙ fiberFunctor _ (Scheme.pointSmallEtale x) ≅
      fiberFunctor _ (Scheme.pointSmallEtale (x ≫ h)) ⋙
        ModuleCat.induceScalars.{u, u, u} (etaleFiberRingMap D x).hom :=
  letI := D.continuous
  letI := D.rightAdjoint
  pullbackCompFiberIso D.ringMap (pointFiberIso h x)

/-- Inverse images preserve the complexes with K-projective geometric fibres. -/
private lemma fiberwiseKProjective_pullback {P : CochainComplex (EtaleModules O Y) ℤ}
    (hP : fiberwiseKProjective O Y P) :
    fiberwiseKProjective O X (((etaleModulePullback D).mapHomologicalComplex (.up ℤ)).obj P) := by
  intro Ω _ _ x
  have := hP Ω (x ≫ h)
  have := isKProjective_map_of_adjunction
    (ModuleCat.induceRestrictScalarsAdj.{u, u, u} (etaleFiberRingMap D x).hom)
    (((fiberFunctor (etaleStructureRing O Y)
      (Scheme.pointSmallEtale (x ≫ h))).mapHomologicalComplex (.up ℤ)).obj P)
  exact (CochainComplex.isKProjective_iff_of_iso
    ((NatIso.mapHomologicalComplex (etalePullbackCompFiberIso D x) (.up ℤ)).app P)).2 this

/-- Inverse images take quasi-isomorphisms between complexes with K-projective geometric fibres to
quasi-isomorphisms. -/
private lemma quasiIso_pullback {P P' : CochainComplex (EtaleModules O Y) ℤ}
    (hP : fiberwiseKProjective O Y P) (hP' : fiberwiseKProjective O Y P') (w : P ⟶ P')
    [QuasiIso w] : QuasiIso (((etaleModulePullback D).mapHomologicalComplex (.up ℤ)).map w) := by
  refine quasiIso_of_fiberFunctor (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X) _
    (fun s ↦ ?_)
  generalize ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField s)) X).2 _) = x
  let G := fiberFunctor (etaleStructureRing O Y) (Scheme.pointSmallEtale (x ≫ h))
  let E := ModuleCat.induceScalars.{u, u, u} (etaleFiberRingMap D x).hom
  have h₁ : CochainComplex.IsKProjective ((G.mapHomologicalComplex (.up ℤ)).obj P) := hP _ _
  have h₂ : CochainComplex.IsKProjective ((G.mapHomologicalComplex (.up ℤ)).obj P') := hP' _ _
  have hw : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map w) :=
    quasiIso_map_of_preservesHomology _ _
  have hw' := homotopyEquivalences_le_quasiIso _ _ _
    (E.homotopyEquivalences_mapHomologicalComplex_map _
      ((CochainComplex.IsKProjective.quasiIso_iff _).1 hw))
  exact ((quasiIso _ _).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (NatIso.mapHomologicalComplex (etalePullbackCompFiberIso D x) (.up ℤ))).app (Arrow.mk w))).2 hw'

attribute [local instance] HasDerivedCategory.standard

/-- Inverse images, followed by the localization functor to the derived category, invert the
quasi-isomorphisms between complexes with K-projective geometric fibres. -/
private lemma derives_etalePullback :
    (inclusionLocalizer (quasiIso (EtaleModules O Y) (.up ℤ)) (fiberwiseKProjective O Y)).Derives
      (etalePullbackBeforeDeriving D) := by
  intro P P' w (hw : QuasiIso w.hom)
  exact Localization.inverts DerivedCategory.Q (quasiIso _ _) _
    (quasiIso_pullback D P.property P'.property w.hom)

set_option linter.style.longLine false in
/-- The displayed native counit composite is a total left derivation of the actual composite pullback. -/
public theorem classical_etale_composite_derivation
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (C : EtalePushforwardCoherence L) (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) :
  EtaleCompositeDerivationSource C f g := by
  have := isLeftDerivabilityStructure_etale O Y
  have := isLeftDerivabilityStructure_etale O Z
  refine ⟨(derives_etalePullback (L.ringed (f ≫ g))).isLeftDerivedFunctor_of_isIso _ ?_⟩
  rintro ⟨P, hP⟩
  have h₁ : IsIso ((etaleDerivedPullbackCounit (L.derived g)).app P) :=
    (derives_etalePullback (L.ringed g)).isIso' _ ⟨P, hP⟩
  have h₂ : IsIso ((etaleDerivedPullbackCounit (L.derived f)).app
      (((etaleModulePullback (L.ringed g)).mapHomologicalComplex (.up ℤ)).obj P)) :=
    (derives_etalePullback (L.ringed f)).isIso' _
      ⟨_, fiberwiseKProjective_pullback (L.ringed g) hP⟩
  change IsIso ((etaleCompositeDerivedComparison C f g).app P)
  dsimp only [etaleCompositeDerivedComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

end Etale
