/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.Points
import MathlibExt.Algebra.Category.ModuleCat.Sheaf.PointStalk
import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.BasisFrames
import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources
import MathlibExt.AlgebraicGeometry.SphericalTwists.CellularPullback

/-!
# Uniqueness of the normalized tensor comparison of Deligne pairings

Fix a morphism of schemes `f : X ⟶ Y`, determinant sources and cubical sources for `f`, module
sheaves `N 0, …, N n` and `B`, `A` on `X`, and an isomorphism `N j ⊗ B ≅ A`. A tensor comparison
(`MathlibExt.AlgebraicGeometry.DeligneCubicalModels.TensorComparisonSources`) identifies, for all
affine presentations over `a : Spec R ⟶ Y`, the tensor product of the local pairings of `N` and of
`N` with `N j` replaced by `B` with the local pairing of `N` with `N j` replaced by `A`. Two such
comparisons agree.

## Main results

* `WantedExt.AlgebraicGeometry.DeligneCubicalModels.tensorComparison_independent`: two tensor
  comparisons with the same sources have the same comparison isomorphism over every `Spec R ⟶ Y`
  and for all presentations of the three faces.

## Proof

Over a chart of the free cover in the first comparison, the common `(n + 2)`-cube has free bases.
The three face vectors and the cube vector generate their pairings, so the cube coefficient is a
unit and the normalization determines both comparisons on a generator.

The scalar compatibility carries this to `Spec R`, because the transition isomorphisms cancel and
module maps that agree on a principal cover are equal. The compatibility takes as input the
coherence of derived pullback and the comparison of derived pullback with derived scalar extension
along each chart, and both are constructed here from the assumed derived functors.

* Coherence of derived pullback: module sheaves on schemes have functorial cellular resolutions,
  and pullback preserves cellular complexes. The stalks of a cellular complex are K-projective, so
  pullback along every morphism preserves quasi-isomorphisms between cellular complexes. Hence the
  derived pullback of a cellular complex is its termwise pullback, the composition comparisons are
  isomorphisms, and the associativity and unit laws follow from those of the termwise pullback.
* Scalar extension: a chart is flat, so derived pullback and derived scalar extension along it are
  computed termwise on all complexes.

## References

Yuan--Zhang, arXiv:2105.13587v9, Section4.2.1, pp107--110, Theorem4.1.3; Knudsen--Mumford,
Sections1--2; Ducrot's determinant cubical structure and tensor quotient extension.
-/

set_option autoImplicit false

noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

universe u

/-! ### Cellular complexes and left adjoints -/

section KProjective

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty CochainComplex
open CochainComplex.HomComplex MathlibExt.CellularResolution
open scoped ZeroObject

/-- The projection of the cone of an identity onto the shifted source. -/
private abbrev coneProj {A : Type*} [Category* A] [Abelian A] (N : CochainComplex A ℤ) :
    mappingCone (𝟙 N) ⟶ N⟦(1 : ℤ)⟧ :=
  (mappingCone.triangle (𝟙 N)).mor₃

/-- The terms of `coneProj` are the negatives of the first projections of the cone. -/
private theorem coneProj_f {A : Type*} [Category* A] [Abelian A] (N : CochainComplex A ℤ) (n : ℤ) :
    (coneProj N).f n = -(mappingCone.fst (𝟙 N)).1.v n (n + 1) rfl := by
  refine mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · rw [mappingCone.inl_v_triangle_mor₃_f, Preadditive.comp_neg, mappingCone.inl_v_fst_v]
    rfl
  · rw [mappingCone.inr_f_triangle_mor₃_f, Preadditive.comp_neg, mappingCone.inr_f_fst_v, neg_zero]

/-- Maps from a projective object lift along the projection from the cone of the identity of an
acyclic complex. -/
private theorem exists_lift_coneProj {A : Type*} [Category* A] [Abelian A]
    {N : CochainComplex A ℤ} (hN : N.Acyclic) (T : A) [Projective T] (n k : ℤ) (hk : n + 1 + 1 = k)
    (a : T ⟶ (mappingCone (𝟙 N)).X (n + 1)) (b : T ⟶ N.X (n + 1))
    (ha : a ≫ (mappingCone (𝟙 N)).d (n + 1) k = 0)
    (hab : a ≫ (mappingCone.fst (𝟙 N)).1.v (n + 1) k (by omega) =
      b ≫ N.d (n + 1) k) :
    ∃ e : T ⟶ (mappingCone (𝟙 N)).X n, e ≫ (mappingCone (𝟙 N)).d n (n + 1) = a ∧
      e ≫ (mappingCone.fst (𝟙 N)).1.v n (n + 1) rfl = -b := by
  let y := a ≫ (mappingCone.snd (𝟙 N)).v (n + 1) (n + 1) (add_zero _)
  have hy : (y + b) ≫ N.d (n + 1) k = 0 := by
    have h1 := mappingCone.d_snd_v (𝟙 N) (n + 1) k (by omega)
    have h2 := congrArg (a ≫ ·) h1
    simp only [reassoc_of% ha, zero_comp, HomologicalComplex.id_f, Category.comp_id,
      Preadditive.comp_add] at h2
    rw [Preadditive.add_comp, ← hab]
    refine (add_comm _ _).trans ?_
    rw [h2, Category.assoc]
  have hex : (N.sc' n (n + 1) k).Exact :=
    (N.exactAt_iff' n (n + 1) k (by simp) (by simp; omega)).1 (hN (n + 1))
  let c : T ⟶ N.X n := hex.liftFromProjective (y + b) hy
  have hc : c ≫ N.d n (n + 1) = y + b := hex.liftFromProjective_comp (y + b) hy
  refine ⟨-(b ≫ (mappingCone.inl (𝟙 N)).v (n + 1) n (by omega)) +
    c ≫ (mappingCone.inr (𝟙 N)).f n, ?_, ?_⟩
  · have h3 := mappingCone.inl_v_d (𝟙 N) (n + 1) n k (by omega) (by omega)
    have h4 := mappingCone.id_X (𝟙 N) (n + 1) k (by omega)
    rw [HomologicalComplex.id_f, Category.id_comp] at h3
    rw [Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc, h3,
      mappingCone.inr_f_d, reassoc_of% hc, Preadditive.comp_sub, ← Category.assoc b, ← hab]
    have h5 := congrArg (a ≫ ·) h4
    simp only [Preadditive.comp_add, Category.comp_id] at h5
    refine Eq.trans ?_ h5
    simp only [y, Preadditive.add_comp, Category.assoc]
    abel
  · simp

variable {C : Type*} [Category* C] [Abelian C] {A : Type*} [Category* A] [Abelian A]
  {L : C ⥤ A} {R : A ⥤ C} [L.Additive] [R.Additive]

/-- A left adjoint functor that sends the generators to projective objects sends cellular complexes
to K-projective complexes. -/
private theorem isKProjective_of_cell (adj : L ⊣ R) {ι : Type*} {G : ι → C}
    (hG : ∀ i, Projective (L.obj (G i))) {K : CochainComplex C ℤ} (hK : Cell G K) :
    CochainComplex.IsKProjective ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let L' := L.mapHomologicalComplex (ComplexShape.up ℤ)
  let R' := R.mapHomologicalComplex (ComplexShape.up ℤ)
  have key : ∀ (N : CochainComplex A ℤ), N.Acyclic → ∀ g : L'.obj K ⟶ N⟦(1 : ℤ)⟧,
      Nonempty (Homotopy g 0) := by
    intro N hN g
    have h1 : (gens G).rlp (R'.map (coneProj N)) := by
      apply rlp_of_exists_lift
      intro i n a b ha hab
      let a' := (adj.homEquiv _ _).symm a
      let b' : L.obj (G i) ⟶ N.X (n + 1) := (adj.homEquiv _ _).symm b
      have ha' : a' ≫ (mappingCone (𝟙 N)).d (n + 1) (n + 2) = 0 := by
        rw [← Adjunction.homEquiv_naturality_right_symm]
        exact (congrArg (adj.homEquiv _ _).symm ha).trans (by simp [Adjunction.homEquiv_counit])
      have hab' : a' ≫ (coneProj N).f (n + 1) = b' ≫ (N⟦(1 : ℤ)⟧).d n (n + 1) := by
        rw [← Adjunction.homEquiv_naturality_right_symm]
        exact (congrArg (adj.homEquiv _ _).symm hab).trans
          (Adjunction.homEquiv_naturality_right_symm _ _ _)
      have := hG i
      have hk : n + 2 = n + 1 + 1 := by ring
      obtain ⟨e, he₁, he₂⟩ := exists_lift_coneProj hN (L.obj (G i)) n (n + 1 + 1) rfl a' b'
        (hk ▸ ha') (by
          have h2 : b' ≫ (N⟦(1 : ℤ)⟧).d n (n + 1) = -(b' ≫ N.d (n + 1) (n + 1 + 1)) := by
            rw [CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
            exact Preadditive.comp_neg _ _
          rw [coneProj_f, h2] at hab'
          exact neg_injective ((Preadditive.comp_neg _ _).symm.trans hab'))
      refine ⟨adj.homEquiv _ _ e, ?_, ?_⟩
      · exact (Adjunction.homEquiv_naturality_right _ _ _).symm.trans
          ((congrArg (adj.homEquiv _ _) he₁).trans (Equiv.apply_symm_apply _ _))
      · refine (Adjunction.homEquiv_naturality_right _ _ _).symm.trans
          ((congrArg (adj.homEquiv _ _) ?_).trans (Equiv.apply_symm_apply _ b))
        rw [coneProj_f]
        refine (Preadditive.comp_neg _ _).trans ?_
        rw [he₂, neg_neg]
        rfl
    let adj' : L' ⊣ R' := MathlibExt.DerivedAdjunction.adjC adj
    have h2 := hK _ h1
    have h3 : CommSq (0 : (0 : CochainComplex C ℤ) ⟶ R'.obj (mappingCone (𝟙 N)))
        (0 : (0 : CochainComplex C ℤ) ⟶ K) (R'.map (coneProj N)) (adj'.homEquiv _ _ g) :=
      ⟨(isZero_zero _).eq_of_src _ _⟩
    let l := h3.lift
    have hl : l ≫ R'.map (coneProj N) = adj'.homEquiv _ _ g := h3.fac_right
    let l' : L'.obj K ⟶ mappingCone (𝟙 N) := (adj'.homEquiv _ _).symm l
    have hl' : l' ≫ coneProj N = g := by
      rw [← Adjunction.homEquiv_naturality_right_symm, hl, Equiv.symm_apply_apply]
    rw [← hl']
    refine ⟨Homotopy.trans (.ofEq (by simp))
      ((((mappingCone.homotopyToZeroOfId N).compRight (coneProj N)).compLeft l').trans
        (.ofEq (by simp)))⟩
  refine ⟨fun {N} g hN => ?_⟩
  let e : (N⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ N := (shiftEquiv (CochainComplex A ℤ) (1 : ℤ)).counitIso.app N
  have hN' : (N⟦(-1 : ℤ)⟧).Acyclic := MathlibExt.CellularFlat.acyclic_shift hN (-1)
  obtain ⟨h⟩ := key _ hN' (g ≫ e.inv)
  exact ⟨Homotopy.trans (.ofEq (by simp)) ((h.compRight e.hom).trans (.ofEq (by simp)))⟩

end KProjective

/-! ### Pullback of quasi-isomorphisms between cellular complexes -/

section Stalks

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite TopologicalSpace
open _root_.AlgebraicGeometry GrothendieckTopology
open MathlibExt.CellularResolution MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.SectionExt MathlibExt.AlgebraicGeometry.CellularPullback

/-- The stalk functor of module sheaves on a scheme at a point. -/
private abbrev stalkAt {Y : Scheme.{u}} (y : Y) :
    Y.Modules ⥤ ModuleCat.{u} (SheafOfModules.pointRing (Opens.pointGrothendieckTopology y)
      Y.ringCatSheaf) :=
  SheafOfModules.stalkFunctor (Opens.pointGrothendieckTopology y) (R := Y.ringCatSheaf)

private instance additive_stalkAt {Y : Scheme.{u}} (y : Y) : (stalkAt y).Additive :=
  inferInstanceAs (SheafOfModules.stalkFunctor (Opens.pointGrothendieckTopology y)
    (R := Y.ringCatSheaf)).Additive

private instance preservesFiniteLimits_stalkAt {Y : Scheme.{u}} (y : Y) :
    PreservesFiniteLimits (stalkAt y) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.stalkFunctor
    (Opens.pointGrothendieckTopology y) (R := Y.ringCatSheaf)))

/-- The skyscraper functor of module sheaves on a scheme at a point. -/
private abbrev skyAt {Y : Scheme.{u}} (y : Y) :
    ModuleCat.{u} (SheafOfModules.pointRing (Opens.pointGrothendieckTopology y)
      Y.ringCatSheaf) ⥤ Y.Modules :=
  SheafOfModules.skyscraperModuleFunctor (Opens.pointGrothendieckTopology y) (R := Y.ringCatSheaf)

/-- The stalk functor is left adjoint to the skyscraper functor. -/
private def stalkSkyAdj {Y : Scheme.{u}} (y : Y) : stalkAt y ⊣ skyAt y :=
  SheafOfModules.stalkSkyscraperAdjunction (Opens.pointGrothendieckTopology y)
    (R := Y.ringCatSheaf)

private instance preservesFiniteColimits_stalkAt {Y : Scheme.{u}} (y : Y) :
    PreservesFiniteColimits (stalkAt y) :=
  have := (stalkSkyAdj y).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} (stalkAt y)

/-- A morphism of complexes of module sheaves on a scheme is a quasi-isomorphism if it is one on the
stalks at all points. -/
private theorem quasiIso_of_stalkAt {Y : Scheme.{u}} {K L : Cochains Y} (φ : K ⟶ L)
    (hφ : ∀ y : Y, QuasiIso (((stalkAt y).mapHomologicalComplex (.up ℤ)).map φ)) :
    QuasiIso φ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let g := HomologicalComplex.homologyMap φ i
  have hg (y : Y) : IsIso ((stalkAt y).map g) := by
    have := hφ y
    have h₁ : IsIso (HomologicalComplex.homologyMap
        (((stalkAt y).mapHomologicalComplex (.up ℤ)).map φ) i) := by
      rw [← quasiIsoAt_iff_isIso_homologyMap]
      infer_instance
    exact (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (stalkAt y))
      ((HomologicalComplex.shortComplexFunctor Y.Modules (.up ℤ) i).map φ)).1 h₁
  have h : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map g) := by
    rw [((Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology
      Y).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨y, rfl⟩ := (ObjectProperty.ofObj_iff _ Ψ).mp hΨ
    let G := forget₂ (ModuleCat.{u} (SheafOfModules.pointRing (Opens.pointGrothendieckTopology y)
      Y.ringCatSheaf)) AddCommGrpCat.{u}
    exact inferInstanceAs (IsIso (G.map ((stalkAt y).map g)))
  exact (isIso_iff_of_reflects_iso (C := SheafOfModules Y.ringCatSheaf) g
    (SheafOfModules.toSheaf Y.ringCatSheaf)).1 h

/-- The stalks of the module sheaves representing sections are projective. -/
private theorem projective_stalkAt_Zf {Y : Scheme.{u}} (y : Y) (V : Y.Opens) :
    Projective ((stalkAt y).obj (Zf V)) where
  factors {T T'} f g _ := by
    let Φ := Opens.pointGrothendieckTopology y
    let adj := stalkSkyAdj y
    have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).1 inferInstance
    let s : Φ.fiber.obj V → T' := secEquiv V _ (adj.homEquiv _ _ f)
    let t : Φ.fiber.obj V → T := fun x => (hg (s x)).choose
    let t' : Zf V ⟶ (skyAt y).obj T := (secEquiv V ((skyAt y).obj T)).symm t
    refine ⟨(adj.homEquiv _ _).symm t', ?_⟩
    rw [← Adjunction.homEquiv_naturality_right_symm]
    refine (Equiv.symm_apply_eq _).2 ((secEquiv V _).injective ?_)
    refine (secEquiv_comp t' ((skyAt y).map g)).trans ?_
    have h1 : secEquiv V _ t' = t := Equiv.apply_symm_apply _ _
    rw [h1]
    funext x
    exact (hg (s x)).choose_spec

/-- Pullback preserves quasi-isomorphisms between cellular complexes. -/
private theorem quasiIso_pullback_map_of_cell {X Y : Scheme.{u}} (f : X ⟶ Y) {K L : Cochains Y}
    (hK : Cell (GG Y) K) (hL : Cell (GG Y) L) (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map φ) := by
  refine quasiIso_of_stalkAt _ fun x => ?_
  let Φ := Opens.pointGrothendieckTopology (f x)
  let Ψ := Opens.pointGrothendieckTopology x
  let β : Φ.fiber ≅ Opens.map f.base ⋙ Ψ.fiber := NatIso.ofComponents (fun U => Iso.refl _)
  let G := (stalkAt (f x)).mapHomologicalComplex (.up ℤ)
  have adj := stalkSkyAdj (f x)
  have hR : (skyAt (f x)).Additive := adj.right_adjoint_additive
  have h₁ : CochainComplex.IsKProjective (G.obj K) :=
    isKProjective_of_cell adj (projective_stalkAt_Zf (f x)) hK
  have h₂ : CochainComplex.IsKProjective (G.obj L) :=
    isKProjective_of_cell adj (projective_stalkAt_Zf (f x)) hL
  obtain ⟨e, he⟩ := (CochainComplex.IsKProjective.quasiIso_iff (G.map φ)).1 inferInstance
  let r := SheafOfModules.pointRingMap f.toRingCatSheafHom β
  let E := ModuleCat.induceScalars.{u, u, u} r.hom
  have h : QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map (G.map φ)) := by
    rw [← he]
    exact (E.mapHomotopyEquiv e).quasiIso_hom
  have hadj : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  let γ : (Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ) ⋙
      (stalkAt x).mapHomologicalComplex (.up ℤ) ≅ G ⋙ E.mapHomologicalComplex (.up ℤ) :=
    Functor.mapHomologicalComplexCompIso
      (SheafOfModules.pullbackCompStalkIso f.toRingCatSheafHom β) (.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).symm
  exact quasiIso_of_arrow_mk_iso (hφ := h) _ _
    (((Functor.mapArrowFunctor _ _).mapIso γ).app (Arrow.mk φ)).symm

end Stalks

/-! ### Coherence of derived pullback -/

section Coherence

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.CellularResolution MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.SectionExt MathlibExt.AlgebraicGeometry.CellularPullback
open MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- The cellular resolution of a complex of module sheaves is a quasi-isomorphism. -/
private theorem quasiIso_ρ_GG {Y : Scheme.{u}} (K : Cochains Y) : QuasiIso ((ρ (GG Y)).app K) :=
  quasiIso_ρ (GG Y) (fun q h => MathlibExt.AlgebraicGeometry.TensorSheaf.epi_of_sections q h) K

/-- Every object of the derived category is represented by a cellular complex. -/
private theorem exists_cell {Y : Scheme.{u}} (K : D Y) :
    ∃ P : Cochains Y, Cell (GG Y) P ∧ Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  have := quasiIso_ρ_GG (DerivedCategory.Q.objPreimage K)
  exact ⟨(res (GG Y)).obj (DerivedCategory.Q.objPreimage K), cell_res _ _,
    ⟨asIso (DerivedCategory.Q.map ((ρ (GG Y)).app _)) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩⟩

/-- A natural transformation out of the derived category that is invertible at cellular complexes
is invertible. -/
private theorem isIso_of_cell {Y : Scheme.{u}} {E : Type*} [Category* E] {F G : D Y ⥤ E}
    (c : F ⟶ G) (h : ∀ P : Cochains Y, Cell (GG Y) P → IsIso (c.app (DerivedCategory.Q.obj P))) :
    IsIso c := by
  have : ∀ K, IsIso (c.app K) := fun K => by
    obtain ⟨P, hP, ⟨e⟩⟩ := exists_cell K
    have := h P hP
    exact (NatTrans.isIso_app_iff_of_iso c e).1 this
  exact NatIso.isIso_of_isIso_app c

/-- Rearranging a composite with two inverted isomorphisms. -/
private theorem comp_eq_of_inv_comp {C : Type*} [Category* C] {A B D D' : C} (a : B ≅ D)
    (b : A ≅ B) (x : A ⟶ D') {E' : D ⟶ D'} (E : D' ⟶ D) (hE : E' ≫ E = 𝟙 _)
    (h : a.inv ≫ b.inv ≫ x = E') : x ≫ E = b.hom ≫ a.hom := by
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq] at h
  rw [h, Category.assoc, Category.assoc, hE, Category.comp_id]

/-- Rearranging a composite with one inverted isomorphism. -/
private theorem inv_comp_eq_id {C : Type*} [Category* C] {A B D : C} (a : A ≅ D) (b : A ≅ B)
    (E : D ⟶ B) (h : a.inv ≫ b.hom = E) : b.inv ≫ a.hom ≫ E = 𝟙 _ := by
  rw [← h, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- Termwise pullbacks of a complex along equal morphisms. -/
private def congrComplexIso {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') (P : Cochains Y) :
    pulledComplex m P ≅ pulledComplex m' P :=
  eqToIso (congrArg (fun q : X ⟶ Y => pulledComplex q P) h)

/-- The terms of `congrComplexIso` are the canonical maps of pullback functors. -/
private theorem congrComplexIso_f {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') (P : Cochains Y)
    (i : ℤ) : (congrComplexIso h P).hom.f i =
      (eqToHom (congrArg Scheme.Modules.pullback h)).app (P.X i) := by
  subst h
  simp [congrComplexIso, pulledComplex]

/-- The canonical maps between pullbacks along equal morphisms are mutually inverse. -/
private theorem eqToHom_app_comp {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') (M : Y.Modules) :
    (eqToHom (congrArg Scheme.Modules.pullback h.symm)).app M ≫
      (eqToHom (congrArg Scheme.Modules.pullback h)).app M = 𝟙 _ := by
  rw [← NatTrans.comp_app, eqToHom_trans, eqToHom_refl, NatTrans.id_app]

/-- Associativity of the termwise pullbacks of a complex. -/
private theorem assoc_complex {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (P : Cochains W) :
    (compositionComplexIso f g (pulledComplex h P)).hom ≫
      (compositionComplexIso (f ≫ g) h P).hom ≫ (congrComplexIso (Category.assoc f g h) P).hom =
    ((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map
        (compositionComplexIso g h P).hom ≫ (compositionComplexIso f (g ≫ h) P).hom := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  have h1 := congrArg (fun t => t.app (P.X i)) (Scheme.Modules.pseudofunctor_associativity f g h)
  have h2 : (congrComplexIso (Category.assoc f g h) P).hom.f i =
      (eqToHom (congrArg Scheme.Modules.pullback (Category.assoc f g h))).app (P.X i) :=
    congrComplexIso_f _ P i
  have h3 := comp_eq_of_inv_comp ((Scheme.Modules.pullbackComp f (g ≫ h)).app (P.X i))
    ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullbackComp g h).app (P.X i)))
    ((Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj (P.X i)) ≫
      (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app (P.X i)) _
    (eqToHom_app_comp (Category.assoc f g h) (P.X i))
    (Eq.trans (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _).symm) h1)
  rw [← h2, Category.assoc] at h3
  exact h3

/-- The unit law of the termwise pullbacks of a complex, for the identity of the source. -/
private theorem left_complex {X Y : Scheme.{u}} (f : X ⟶ Y) (P : Cochains Y) :
    (identityComplexIso X (pulledComplex f P)).inv ≫ (compositionComplexIso (𝟙 X) f P).hom ≫
      (congrComplexIso (Category.id_comp f) P).hom = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  have h1 := congrArg (fun t => t.app (P.X i)) (Scheme.Modules.pseudofunctor_right_unitality f)
  have h2 : (congrComplexIso (Category.id_comp f) P).hom.f i =
      (eqToHom (congrArg Scheme.Modules.pullback (Category.id_comp f))).app (P.X i) :=
    congrComplexIso_f _ P i
  exact inv_comp_eq_id ((Scheme.Modules.pullbackComp (𝟙 X) f).app (P.X i))
    ((Scheme.Modules.pullbackId X).app ((Scheme.Modules.pullback f).obj (P.X i))) _
    ((Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm) h1).trans h2.symm)

/-- The unit law of the termwise pullbacks of a complex, for the identity of the target. -/
private theorem right_complex {X Y : Scheme.{u}} (f : X ⟶ Y) (P : Cochains Y) :
    ((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map
        (identityComplexIso Y P).inv ≫ (compositionComplexIso f (𝟙 Y) P).hom ≫
      (congrComplexIso (Category.comp_id f) P).hom = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  have h1 := congrArg (fun t => t.app (P.X i)) (Scheme.Modules.pseudofunctor_left_unitality f)
  have h2 : (congrComplexIso (Category.comp_id f) P).hom.f i =
      (eqToHom (congrArg Scheme.Modules.pullback (Category.comp_id f))).app (P.X i) :=
    congrComplexIso_f _ P i
  exact inv_comp_eq_id ((Scheme.Modules.pullbackComp f (𝟙 Y)).app (P.X i))
    ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullbackId Y).app (P.X i))) _
    ((Eq.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm) h1).trans h2.symm)

variable [HasDerivedPullbacks.{u}]

/-- The derived pullback of a cellular complex is its termwise pullback. -/
private theorem isIso_counit_of_cell {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Cochains Y}
    (hK : Cell (GG Y) K) : IsIso ((derivedPullbackCounit f).app K) := by
  have hF : ∀ {K L : Cochains Y} (_ : Cell (GG Y) K) (_ : Cell (GG Y) L) (φ : K ⟶ L)
      (_ : QuasiIso φ), IsIso ((pullbackSource f).map φ) := fun hK hL φ _ => by
    have := quasiIso_pullback_map_of_cell f hK hL φ
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map
      (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map φ)))
  have h0 : IsIso ((pullbackSource f).map ((ρ (GG Y)).app K)) :=
    hF (cell_res _ K) hK _ (quasiIso_ρ_GG K)
  refine MathlibExt.LeftDerivedResolution.isIso_counit (W := quasiIso Y) (L := DerivedCategory.Q)
    (derivedPullback f) (derivedPullbackCounit f) (res (GG Y)) (ρ (GG Y)) quasiIso_ρ_GG ?_
    (fun K => hF (cell_res _ _) (cell_res _ K) _ (quasiIso_ρ_GG _)) K
  intro K L φ hφ
  have hφ' : QuasiIso φ := hφ
  refine hF (cell_res _ K) (cell_res _ L) _ ?_
  have h1 : (res (GG Y)).map φ ≫ (ρ (GG Y)).app L = (ρ (GG Y)).app K ≫ φ :=
    (ρ (GG Y)).naturality φ
  have h2 := quasiIso_ρ_GG L
  have h3 := quasiIso_ρ_GG K
  have h4 : QuasiIso ((res (GG Y)).map φ ≫ (ρ (GG Y)).app L) := by
    rw [h1]
    infer_instance
  exact quasiIso_of_comp_right _ ((ρ (GG Y)).app L)

/-- The comparison of a complex with its termwise pullback along the identity. -/
private def idCounit (X : Scheme.{u}) :
    DerivedCategory.Q ⋙ 𝟭 (D X) ⟶ pullbackSource (𝟙 X) where
  app P := DerivedCategory.Q.map (identityComplexIso X P).inv
  naturality P Q φ := by
    change DerivedCategory.Q.map φ ≫ DerivedCategory.Q.map _ = DerivedCategory.Q.map _ ≫
      DerivedCategory.Q.map (((Scheme.Modules.pullback (𝟙 X)).mapHomologicalComplex (.up ℤ)).map φ)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun i =>
      (Scheme.Modules.pullbackId X).inv.naturality (φ.f i))

/-- The map from the identity to the derived pullback along the identity. -/
private def idComparison (X : Scheme.{u}) : 𝟭 (D X) ⟶ derivedPullback (𝟙 X) :=
  (derivedPullback (𝟙 X)).leftDerivedLift (derivedPullbackCounit (𝟙 X)) (quasiIso X) _
    (idCounit X)

/-- The defining equation of `idComparison` on complexes. -/
private theorem idComparison_fac (X : Scheme.{u}) (P : Cochains X) :
    (idComparison X).app (DerivedCategory.Q.obj P) ≫ (derivedPullbackCounit (𝟙 X)).app P =
      DerivedCategory.Q.map (identityComplexIso X P).inv :=
  (derivedPullback (𝟙 X)).leftDerived_fac_app (derivedPullbackCounit (𝟙 X)) (quasiIso X) _
    (idCounit X) P

private instance isIso_idComparison (X : Scheme.{u}) : IsIso (idComparison X) := by
  refine isIso_of_cell _ fun P hP => ?_
  have h1 := isIso_counit_of_cell (𝟙 X) hP
  have h2 : IsIso ((idComparison X).app (DerivedCategory.Q.obj P) ≫
      (derivedPullbackCounit (𝟙 X)).app P) := by
    rw [idComparison_fac]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedPullbackCounit (𝟙 X)).app P)

/-- The normalized identity comparison of derived pullback. -/
private def identityData (X : Scheme.{u}) : IdentityData X where
  comparison := (asIso (idComparison X)).symm
  normalization P := by
    change (inv (idComparison X)).app _ = _
    rw [NatIso.isIso_inv_app]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [← Category.assoc, idComparison_fac, ← Functor.map_comp, Iso.inv_hom_id]
    exact DerivedCategory.Q.map_id P

section composition

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The comparison of the composite of two derived pullbacks with the termwise pullback along the
composite. -/
private def compCounit :
    DerivedCategory.Q ⋙ derivedPullback g ⋙ derivedPullback f ⟶ pullbackSource (f ≫ g) where
  app P := (derivedPullback f).map ((derivedPullbackCounit g).app P) ≫
    (derivedPullbackCounit f).app (pulledComplex g P) ≫
      DerivedCategory.Q.map (compositionComplexIso f g P).hom
  naturality P Q φ := by
    let φ' : pulledComplex g P ⟶ pulledComplex g Q :=
      ((Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).map φ
    have h1 : (derivedPullback g).map (DerivedCategory.Q.map φ) ≫ (derivedPullbackCounit g).app Q =
        (derivedPullbackCounit g).app P ≫ DerivedCategory.Q.map φ' :=
      (derivedPullbackCounit g).naturality φ
    have h2 : (derivedPullback f).map (DerivedCategory.Q.map φ') ≫
        (derivedPullbackCounit f).app (pulledComplex g Q) =
        (derivedPullbackCounit f).app (pulledComplex g P) ≫ DerivedCategory.Q.map
          (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map φ') :=
      (derivedPullbackCounit f).naturality φ'
    have h3 : ((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map φ' ≫
        (compositionComplexIso f g Q).hom = (compositionComplexIso f g P).hom ≫
          ((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex (.up ℤ)).map φ :=
      HomologicalComplex.hom_ext _ _ fun i =>
        (Scheme.Modules.pullbackComp f g).hom.naturality (φ.f i)
    change (derivedPullback f).map ((derivedPullback g).map (DerivedCategory.Q.map φ)) ≫ _ =
      _ ≫ DerivedCategory.Q.map
        (((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex (.up ℤ)).map φ)
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, reassoc_of% h2, ← Functor.map_comp,
      h3, Functor.map_comp, Category.assoc, Category.assoc]

/-- The map from the composite of two derived pullbacks to the derived pullback along the
composite. -/
private def compComparison :
    derivedPullback g ⋙ derivedPullback f ⟶ derivedPullback (f ≫ g) :=
  (derivedPullback (f ≫ g)).leftDerivedLift (derivedPullbackCounit (f ≫ g)) (quasiIso Z) _
    (compCounit f g)

/-- The defining equation of `compComparison` on complexes. -/
private theorem compComparison_fac (P : Cochains Z) :
    (compComparison f g).app (DerivedCategory.Q.obj P) ≫ (derivedPullbackCounit (f ≫ g)).app P =
      (derivedPullback f).map ((derivedPullbackCounit g).app P) ≫
        (derivedPullbackCounit f).app (pulledComplex g P) ≫
        DerivedCategory.Q.map (compositionComplexIso f g P).hom :=
  (derivedPullback (f ≫ g)).leftDerived_fac_app (derivedPullbackCounit (f ≫ g)) (quasiIso Z) _
    (compCounit f g) P

private instance isIso_compComparison : IsIso (compComparison f g) := by
  refine isIso_of_cell _ fun P hP => ?_
  have h1 := isIso_counit_of_cell (f ≫ g) hP
  have h2 : IsIso ((compComparison f g).app (DerivedCategory.Q.obj P) ≫
      (derivedPullbackCounit (f ≫ g)).app P) := by
    rw [compComparison_fac]
    have h3 := isIso_counit_of_cell g hP
    have h4 : IsIso ((derivedPullbackCounit f).app (pulledComplex g P)) :=
      isIso_counit_of_cell f (cell_pullback g hP)
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedPullbackCounit (f ≫ g)).app P)

/-- The normalized composition comparison of derived pullback. -/
private def compositionData : CompositionData f g where
  comparison := asIso (compComparison f g)
  normalization P := compComparison_fac f g P

end composition

/-- The canonical map between derived pullbacks along equal morphisms. -/
private def eqTrans {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') :
    derivedPullback m ⟶ derivedPullback m' :=
  eqToHom (congrArg (fun q : X ⟶ Y => derivedPullback q) h)

/-- The components of `eqTrans` are the canonical maps of objects. -/
private theorem eqTrans_app {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') (K : D Y) :
    (eqTrans h).app K = eqToHom (congrArg (fun q : X ⟶ Y => (derivedPullback q).obj K) h) := by
  subst h
  simp [eqTrans]

/-- Compatibility of `eqTrans` with the counits of derived pullback. -/
private theorem eqTrans_counit {X Y : Scheme.{u}} {m m' : X ⟶ Y} (h : m = m') (P : Cochains Y) :
    (eqTrans h).app (DerivedCategory.Q.obj P) ≫ (derivedPullbackCounit m').app P =
      (derivedPullbackCounit m).app P ≫ DerivedCategory.Q.map (congrComplexIso h P).hom := by
  subst h
  exact (Category.id_comp _).trans ((congrArg ((derivedPullbackCounit m).app P ≫ ·)
    (DerivedCategory.Q.map_id _)).trans (Category.comp_id _)).symm

/-- Derived pullback satisfies the associativity and unit laws, with the comparisons normalized by
the cochain counits. -/
private def coherence : Coherence.{u} where
  identity := identityData
  composition f g := compositionData f g
  associativity {X Y Z W} f g h K := by
    let γ₁ : derivedPullback h ⋙ derivedPullback g ⋙ derivedPullback f ⟶
        derivedPullback (f ≫ g ≫ h) :=
      Functor.whiskerLeft (derivedPullback h) (compComparison f g) ≫ compComparison (f ≫ g) h ≫
        eqTrans (Category.assoc f g h)
    let γ₂ : derivedPullback h ⋙ derivedPullback g ⋙ derivedPullback f ⟶
        derivedPullback (f ≫ g ≫ h) :=
      Functor.whiskerRight (compComparison g h) (derivedPullback f) ≫ compComparison f (g ≫ h)
    have hγ : γ₁ = γ₂ := by
      apply (derivedPullback (f ≫ g ≫ h)).leftDerived_ext (derivedPullbackCounit (f ≫ g ≫ h))
        (quasiIso W)
      refine NatTrans.ext (funext fun P => ?_)
      change ((compComparison f g).app _ ≫ (compComparison (f ≫ g) h).app _ ≫
        (eqTrans _).app _) ≫ (derivedPullbackCounit (f ≫ g ≫ h)).app P =
        ((derivedPullback f).map ((compComparison g h).app _) ≫ (compComparison f (g ≫ h)).app _) ≫
          (derivedPullbackCounit (f ≫ g ≫ h)).app P
      have e1 : (compComparison f g).app ((derivedPullback h).obj (DerivedCategory.Q.obj P)) ≫
          (derivedPullback (f ≫ g)).map ((derivedPullbackCounit h).app P) =
          (derivedPullback f).map ((derivedPullback g).map ((derivedPullbackCounit h).app P)) ≫
            (compComparison f g).app (DerivedCategory.Q.obj (pulledComplex h P)) :=
        ((compComparison f g).naturality ((derivedPullbackCounit h).app P)).symm
      have e2 : (derivedPullback f).map (DerivedCategory.Q.map (compositionComplexIso g h P).hom) ≫
          (derivedPullbackCounit f).app (pulledComplex (g ≫ h) P) =
          (derivedPullbackCounit f).app (pulledComplex g (pulledComplex h P)) ≫
            DerivedCategory.Q.map (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map
              (compositionComplexIso g h P).hom) :=
        (derivedPullbackCounit f).naturality (compositionComplexIso g h P).hom
      have e4 : (derivedPullback f).map ((compComparison g h).app (DerivedCategory.Q.obj P)) ≫
          (derivedPullback f).map ((derivedPullbackCounit (g ≫ h)).app P) =
          (derivedPullback f).map ((derivedPullback g).map ((derivedPullbackCounit h).app P)) ≫
            (derivedPullback f).map ((derivedPullbackCounit g).app (pulledComplex h P)) ≫
            (derivedPullback f).map (DerivedCategory.Q.map (compositionComplexIso g h P).hom) := by
        rw [← Functor.map_comp, compComparison_fac g h P, Functor.map_comp, Functor.map_comp]
      have e3 := congrArg DerivedCategory.Q.map (assoc_complex f g h P)
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at e3
      rw [Category.assoc, Category.assoc, eqTrans_counit,
        reassoc_of% (compComparison_fac (f ≫ g) h P), reassoc_of% e1,
        reassoc_of% (compComparison_fac f g (pulledComplex h P)), e3,
        Category.assoc, compComparison_fac f (g ≫ h) P, reassoc_of% e4, reassoc_of% e2]
    have h1 := congrArg (fun t => t.app K) hγ
    rw [← eqTrans_app (Category.assoc f g h) K]
    exact h1
  left_identity {X Y} f K := by
    let γ : derivedPullback f ⟶ derivedPullback f :=
      Functor.whiskerLeft (derivedPullback f) (idComparison X) ≫ compComparison (𝟙 X) f ≫
        eqTrans (Category.id_comp f)
    have hγ : γ = 𝟙 _ := by
      apply (derivedPullback f).leftDerived_ext (derivedPullbackCounit f) (quasiIso Y)
      refine NatTrans.ext (funext fun P => ?_)
      change ((idComparison X).app _ ≫ (compComparison (𝟙 X) f).app _ ≫ (eqTrans _).app _) ≫
        (derivedPullbackCounit f).app P = 𝟙 _ ≫ (derivedPullbackCounit f).app P
      have e1 : (idComparison X).app ((derivedPullback f).obj (DerivedCategory.Q.obj P)) ≫
          (derivedPullback (𝟙 X)).map ((derivedPullbackCounit f).app P) =
          (derivedPullbackCounit f).app P ≫
            (idComparison X).app (DerivedCategory.Q.obj (pulledComplex f P)) :=
        ((idComparison X).naturality ((derivedPullbackCounit f).app P)).symm
      have e3 := congrArg DerivedCategory.Q.map (left_complex f P)
      rw [Functor.map_comp, Functor.map_comp] at e3
      rw [Category.assoc, Category.assoc, eqTrans_counit,
        reassoc_of% (compComparison_fac (𝟙 X) f P), reassoc_of% e1,
        reassoc_of% (idComparison_fac X (pulledComplex f P)), e3]
      exact (congrArg (_ ≫ ·) (DerivedCategory.Q.map_id _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have h1 : (idComparison X).app ((derivedPullback f).obj K) ≫ (compComparison (𝟙 X) f).app K ≫
        (eqTrans (Category.id_comp f)).app K = 𝟙 _ := congrArg (fun t => t.app K) hγ
    rw [← eqTrans_app (Category.id_comp f) K]
    change _ = (inv (idComparison X)).app _
    rw [NatIso.isIso_inv_app]
    exact IsIso.eq_inv_of_hom_inv_id h1
  right_identity {X Y} f K := by
    let γ : derivedPullback f ⟶ derivedPullback f :=
      Functor.whiskerRight (idComparison Y) (derivedPullback f) ≫ compComparison f (𝟙 Y) ≫
        eqTrans (Category.comp_id f)
    have hγ : γ = 𝟙 _ := by
      apply (derivedPullback f).leftDerived_ext (derivedPullbackCounit f) (quasiIso Y)
      refine NatTrans.ext (funext fun P => ?_)
      change ((derivedPullback f).map ((idComparison Y).app _) ≫ (compComparison f (𝟙 Y)).app _ ≫
        (eqTrans _).app _) ≫ (derivedPullbackCounit f).app P =
          𝟙 _ ≫ (derivedPullbackCounit f).app P
      have e2 : (derivedPullback f).map (DerivedCategory.Q.map (identityComplexIso Y P).inv) ≫
          (derivedPullbackCounit f).app (pulledComplex (𝟙 Y) P) =
          (derivedPullbackCounit f).app P ≫
            DerivedCategory.Q.map (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map
              (identityComplexIso Y P).inv) :=
        (derivedPullbackCounit f).naturality (identityComplexIso Y P).inv
      have e3 := congrArg DerivedCategory.Q.map (right_complex f P)
      rw [Functor.map_comp, Functor.map_comp] at e3
      rw [Category.assoc, Category.assoc, eqTrans_counit,
        reassoc_of% (compComparison_fac f (𝟙 Y) P), ← Functor.map_comp_assoc,
        idComparison_fac Y P, reassoc_of% e2, e3]
      exact (congrArg (_ ≫ ·) (DerivedCategory.Q.map_id _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have h1 : (derivedPullback f).map ((idComparison Y).app K) ≫ (compComparison f (𝟙 Y)).app K ≫
        (eqTrans (Category.comp_id f)).app K = 𝟙 _ := congrArg (fun t => t.app K) hγ
    rw [← eqTrans_app (Category.comp_id f) K]
    change _ = (derivedPullback f).map ((inv (idComparison Y)).app _)
    rw [NatIso.isIso_inv_app, Functor.map_inv]
    exact IsIso.eq_inv_of_hom_inv_id h1

end Coherence

/-! ### Derived pullback and scalar extension along a flat ring map -/

section FlatComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- A natural isomorphism between the precomposed functors lifts to the localization with
prescribed components on localized objects. -/
private theorem exists_iso_of_localization {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {F G : D ⥤ E}
    (τ : L ⋙ F ≅ L ⋙ G) : ∃ γ : F ≅ G, ∀ P, γ.hom.app (L.obj P) = τ.hom.app P := by
  let _ : Localization.Lifting L W (L ⋙ F) F := ⟨Iso.refl _⟩
  let _ : Localization.Lifting L W (L ⋙ G) G := ⟨Iso.refl _⟩
  refine ⟨Localization.liftNatIso L W (L ⋙ F) (L ⋙ G) F G τ, fun P => ?_⟩
  refine (Localization.liftNatTrans_app L W (L ⋙ F) (L ⋙ G) F G τ.hom P).trans ?_
  change 𝟙 _ ≫ τ.hom.app P ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

variable [HasDerivedPullbacks.{u}] [HasDerivedScalarExtensions.{u}]

/-- The comparison of derived pullback with derived scalar extension along a flat ring map. -/
private theorem nonempty_derivedComparison {R S : CommRingCat.{u}} (g : R ⟶ S)
    [PreservesFiniteLimits (tilde.functor R)] [PreservesFiniteLimits (tilde.functor S)]
    [Flat (Spec.map g)] : Nonempty (DerivedComparison g) := by
  have hg : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} g.hom) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Flat.SpecMap_iff.1 inferInstance)
  have hg' : (ModuleCat.extendScalars.{u, u, u} g.hom).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} g.hom).left_adjoint_additive
  have hg'' : PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, u} g.hom) :=
    have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} g.hom).leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  have h1 : IsIso (derivedPullbackCounit (Spec.map g)) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts (W := quasiIso (Spec R))
      (derivedPullback (Spec.map g)) (derivedPullbackCounit (Spec.map g)) fun K L φ hφ => by
        have : QuasiIso φ := hφ
        exact inferInstanceAs (IsIso (DerivedCategory.Q.map
          (((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex (.up ℤ)).map φ)))
  have h2 : IsIso (derivedScalarExtensionCounit g) :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts (W := ringQuasiIso R)
      (derivedScalarExtension g) (derivedScalarExtensionCounit g) fun K L φ hφ => by
        have : QuasiIso φ := hφ
        exact inferInstanceAs (IsIso (DerivedCategory.Q.map
          (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (.up ℤ)).map φ)))
  let A (P : CochainComplex (ModuleCat.{u} R) ℤ) :
      (derivedTilde R ⋙ derivedPullback (Spec.map g)).obj (DerivedCategory.Q.obj P) ≅
        DerivedCategory.Q.obj (tildeComplex S (scalarComplex g P)) :=
    (derivedPullback (Spec.map g)).mapIso ((derivedTildeFactors R).app P) ≪≫
      asIso ((derivedPullbackCounit (Spec.map g)).app (tildeComplex R P)) ≪≫
      DerivedCategory.Q.mapIso (cochainComparison g P)
  let B (P : CochainComplex (ModuleCat.{u} R) ℤ) :
      (derivedScalarExtension g ⋙ derivedTilde S).obj (DerivedCategory.Q.obj P) ≅
        DerivedCategory.Q.obj (tildeComplex S (scalarComplex g P)) :=
    (derivedTilde S).mapIso (asIso ((derivedScalarExtensionCounit g).app P)) ≪≫
      (derivedTildeFactors S).app (scalarComplex g P)
  let T {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (φ : P ⟶ Q) :
      tildeComplex S (scalarComplex g P) ⟶ tildeComplex S (scalarComplex g Q) :=
    ((tilde.functor S).mapHomologicalComplex (.up ℤ)).map
      (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (.up ℤ)).map φ)
  have hA {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (φ : P ⟶ Q) :
      (derivedPullback (Spec.map g)).map ((derivedTilde R).map (DerivedCategory.Q.map φ)) ≫
        (A Q).hom = (A P).hom ≫ DerivedCategory.Q.map (T φ) := by
    let φ' : tildeComplex R P ⟶ tildeComplex R Q :=
      ((tilde.functor R).mapHomologicalComplex (.up ℤ)).map φ
    have e1 : (derivedTilde R).map (DerivedCategory.Q.map φ) ≫ (derivedTildeFactors R).hom.app Q =
        (derivedTildeFactors R).hom.app P ≫ DerivedCategory.Q.map φ' :=
      (derivedTildeFactors R).hom.naturality φ
    have e2 : (derivedPullback (Spec.map g)).map (DerivedCategory.Q.map φ') ≫
        (derivedPullbackCounit (Spec.map g)).app (tildeComplex R Q) =
        (derivedPullbackCounit (Spec.map g)).app (tildeComplex R P) ≫ DerivedCategory.Q.map
          (((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex (.up ℤ)).map φ') :=
      (derivedPullbackCounit (Spec.map g)).naturality φ'
    have e3 : ((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex (.up ℤ)).map φ' ≫
        (cochainComparison g Q).hom = (cochainComparison g P).hom ≫ T φ :=
      HomologicalComplex.hom_ext _ _ fun i =>
        (AffineCoefficientModules.pullbackTildeIso g).hom.naturality (φ.f i)
    change _ ≫ (derivedPullback (Spec.map g)).map ((derivedTildeFactors R).hom.app Q) ≫
      (derivedPullbackCounit (Spec.map g)).app (tildeComplex R Q) ≫
      DerivedCategory.Q.map (cochainComparison g Q).hom =
      ((derivedPullback (Spec.map g)).map ((derivedTildeFactors R).hom.app P) ≫
      (derivedPullbackCounit (Spec.map g)).app (tildeComplex R P) ≫
      DerivedCategory.Q.map (cochainComparison g P).hom) ≫ _
    rw [← Functor.map_comp_assoc, e1, Functor.map_comp_assoc, reassoc_of% e2, ← Functor.map_comp,
      e3, Functor.map_comp, Category.assoc, Category.assoc]
  have hB {P Q : CochainComplex (ModuleCat.{u} R) ℤ} (φ : P ⟶ Q) :
      (derivedTilde S).map ((derivedScalarExtension g).map (DerivedCategory.Q.map φ)) ≫
        (B Q).hom = (B P).hom ≫ DerivedCategory.Q.map (T φ) := by
    let φ' : scalarComplex g P ⟶ scalarComplex g Q :=
      ((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex (.up ℤ)).map φ
    have e1 : (derivedScalarExtension g).map (DerivedCategory.Q.map φ) ≫
        (derivedScalarExtensionCounit g).app Q =
        (derivedScalarExtensionCounit g).app P ≫ DerivedCategory.Q.map φ' :=
      (derivedScalarExtensionCounit g).naturality φ
    have e2 : (derivedTilde S).map (DerivedCategory.Q.map φ') ≫
        (derivedTildeFactors S).hom.app (scalarComplex g Q) =
        (derivedTildeFactors S).hom.app (scalarComplex g P) ≫ DerivedCategory.Q.map (T φ) :=
      (derivedTildeFactors S).hom.naturality φ'
    change _ ≫ (derivedTilde S).map ((derivedScalarExtensionCounit g).app Q) ≫
      (derivedTildeFactors S).hom.app (scalarComplex g Q) =
      ((derivedTilde S).map ((derivedScalarExtensionCounit g).app P) ≫
        (derivedTildeFactors S).hom.app (scalarComplex g P)) ≫ _
    rw [← Functor.map_comp_assoc, e1, Functor.map_comp_assoc, e2, Category.assoc]
  obtain ⟨γ, hγ⟩ := exists_iso_of_localization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (F := derivedTilde R ⋙ derivedPullback (Spec.map g))
    (G := derivedScalarExtension g ⋙ derivedTilde S)
    (NatIso.ofComponents (fun P => A P ≪≫ (B P).symm) (fun {P Q} φ => by
      change (derivedPullback (Spec.map g)).map ((derivedTilde R).map (DerivedCategory.Q.map φ)) ≫
        (A Q).hom ≫ (B Q).inv = ((A P).hom ≫ (B P).inv) ≫
        (derivedTilde S).map ((derivedScalarExtension g).map (DerivedCategory.Q.map φ))
      rw [reassoc_of% (hA φ), Category.assoc]
      refine congrArg ((A P).hom ≫ ·) ?_
      rw [Iso.comp_inv_eq, Category.assoc, hB φ, Iso.inv_hom_id_assoc]))
  refine ⟨⟨γ, fun P => ?_⟩⟩
  change (A P).hom = _
  rw [hγ]
  change (A P).hom = ((A P).hom ≫ (B P).inv) ≫ (B P).hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end FlatComparison

/-! ### Uniqueness on free charts and descent -/

section Descent

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries RelativeDeterminantPairings GlobalBoundedDeterminantModels
open DeligneSymbolModels DeligneCubicalModels OpenDeligneSymbolSources CanonicalKoszulDeterminants
open CanonicalKoszulDeterminants.Construction
open scoped TensorProduct

/-- For module maps that agree after localization, at each `x : M` the difference `φ x - ψ x` is
killed by some power of `r` (depending on `x`). -/
private theorem exists_pow_smul_eq_zero {R S : CommRingCat.{0}} (g : R ⟶ S) [inst : Algebra R S]
    (hg : g.hom = algebraMap R S) (r : R) [hr : IsLocalization.Away r S]
    {M N : ModuleCat.{0} R} (φ ψ : M ⟶ N)
    (h : (ModuleCat.extendScalars.{0, 0, 0} g.hom).map φ = (ModuleCat.extendScalars g.hom).map ψ)
    (x : M) : ∃ k : ℕ, r ^ k • (φ x - ψ x) = 0 := by
  have e : inst = g.hom.toAlgebra := Algebra.algebra_ext _ _ fun x => (congrArg (· x) hg).symm
  subst e
  let _ := g.hom.toAlgebra
  have h1 : (1 : S) ⊗ₜ[R] φ x = (1 : S) ⊗ₜ[R] ψ x := by
    have := congrArg (fun t => t.hom ((1 : S) ⊗ₜ[R] x)) h
    exact this
  have h2 : TensorProduct.mk R S N 1 (φ x - ψ x) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers r) (TensorProduct.mk R S N 1)).1 h2
  exact ⟨k, hk⟩

/-- Module maps that agree after every localization of a principal cover are equal. -/
private theorem hom_ext_of_cover {R : CommRingCat.{0}} {ι : Type} (S : ι → CommRingCat.{0})
    (r : ι → R) (m : ∀ c, R ⟶ S c) [∀ c, Algebra R (S c)]
    (hm : ∀ c, (m c).hom = algebraMap R (S c)) [∀ c, IsLocalization.Away (r c) (S c)]
    (cover : ∀ x : Spec R, ∃ (c : ι) (y : Spec (S c)), Spec.map (m c) y = x)
    {M N : ModuleCat.{0} R} (φ ψ : M ⟶ N)
    (h : ∀ c, (ModuleCat.extendScalars.{0, 0, 0} (m c).hom).map φ =
      (ModuleCat.extendScalars (m c).hom).map ψ) : φ = ψ := by
  ext x
  rw [← sub_eq_zero]
  by_contra hz
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R N (φ x - ψ x))
  have hI : I ≠ ⊤ := fun h0 => hz (by
    have h1 : (1 : R) ∈ I := h0 ▸ Submodule.mem_top
    simpa [I] using h1)
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨c, y, hy⟩ := cover ⟨p, hp.isPrime⟩
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero (m c) (hm c) (r c) φ ψ (h c) x
  have h1 : r c ^ k ∈ p := hIp (by simpa [I] using hk)
  have h2 : r c ∈ p := hp.isPrime.mem_of_pow_mem k h1
  have h3 : (m c).hom (r c) ∈ y.asIdeal := by
    have h4 : (Spec.map (m c) y).asIdeal = p := congrArg PrimeSpectrum.asIdeal hy
    rw [← h4] at h2
    exact h2
  refine y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 ?_)
  rw [hm]
  exact IsLocalization.Away.algebraMap_isUnit (r c)

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

-- The assumptions are those of the frozen statement below.
set_option linter.concreteInstances false in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart with free bases of the common cube, the normalized comparator is
determined by the generators. -/
private theorem comparison_eq_of_bases {X Y : Scheme.{0}} (I : DeterminantSources)
    (f : X ⟶ Y) (n : ℕ) (C : CubicalSources I f n) (N : Fin (n + 1) → X.Modules)
    (j : Fin (n + 1)) (B A : X.Modules) (e : CurvePositivity.moduleTensor X (N j) B ≅ A)
    (S T : TensorComparisonSources I f n C N j B A e)
    (R : CommRingCat.{0}) (a : Spec R ⟶ Y)
    (P : ∀ face : Fin 3, Presentations f (splitFaceLines n N j B A face) R a)
    (Q : Presentations f (splitCubeLines n N B) R a) (O : TensorOriginSources n N j B A e)
    (F : (AffineDerivedCoefficientModules.derivedTilde R).FullyFaithful)
    (V : FreeSubsetBases R (fun t ↦ (Q t).complex)) :
    S.comparison R a P = T.comparison R a P := by
  let v (face : Fin 3) : Frame (localPairing (P face)) :=
    Frame.map (pairingSamePresentation I (tensorSharedPresentations f n Q O face) (P face) F)
      (pairingFrame (fun t ↦ (tensorSharedPresentations f n Q O face t).complex)
        (tensorSharedBases f n Q O V face) (subsets (n + 1)))
  let w : Frame (ModuleCat.of R R) :=
    Frame.map (C.cube (splitCubeLines n N B) S.cubeLine R a Q)
      (pairingFrame (fun t ↦ (Q t).complex) V (subsets (n + 2)))
  have hv (face : Fin 3) : (v face).vec =
      (pairingSamePresentation I (tensorSharedPresentations f n Q O face) (P face) F).hom
        (pairingVector R (fun t ↦ (tensorSharedPresentations f n Q O face t).complex)
          (tensorSharedBases f n Q O V face) (subsets (n + 1))) :=
    congrArg (pairingSamePresentation I (tensorSharedPresentations f n Q O face) (P face) F).hom
      (pairing_vec _ _ _)
  have hw : w.vec = (C.cube (splitCubeLines n N B) S.cubeLine R a Q).hom
      (pairingVector R (fun t ↦ (Q t).complex) V (subsets (n + 2))) :=
    congrArg (C.cube (splitCubeLines n N B) S.cubeLine R a Q).hom (pairing_vec _ _ _)
  have hu : IsUnit (show R from w.vec) := ((Frame.unit R).ratio w).isUnit
  have hS := S.normalized R a P Q O F V
  have hT := T.normalized R a P Q O F V
  dsimp only at hS hT
  rw [← hw, ← hv 0, ← hv 1, ← hv 2] at hS hT
  have h1 : (S.comparison R a P).hom ((v 0).vec ⊗ₜ[R] (v 1).vec) =
      (T.comparison R a P).hom ((v 0).vec ⊗ₜ[R] (v 1).vec) :=
    hu.smul_left_cancel.1 (hS.trans hT.symm)
  ext x
  have hx := ((v 0).tensor (v 1)).gen x
  rw [← hx]
  refine (map_smul (S.comparison R a P).hom.hom _ _).trans
    (Eq.trans ?_ (map_smul (T.comparison R a P).hom.hom _ _).symm)
  exact congrArg (((v 0).tensor (v 1)).coord x • ·) h1

end Descent

end WantedExt.AlgebraicGeometry.DeligneCubicalModels

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries RelativeDeterminantPairings GlobalBoundedDeterminantModels
open DeligneSymbolModels DeligneCubicalModels OpenDeligneSymbolSources CanonicalKoszulDeterminants

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

-- The promoted statement retains the concrete instance binders and the spacing of the wanted
-- declaration.
set_option linter.concreteInstances false in
set_option linter.style.whitespace false in
/-- Same source tensors have a unique normalized comparator, including localization descent. -/
public theorem tensorComparison_independent {X Y : Scheme.{0}} (I : DeterminantSources)
    (f : X ⟶ Y) (n : ℕ) (C : CubicalSources I f n) (N : Fin (n+1) → X.Modules)
    (j : Fin (n+1)) (B A : X.Modules) (e : CurvePositivity.moduleTensor X (N j) B ≅ A)
    (S T : TensorComparisonSources I f n C N j B A e)
    (R : CommRingCat.{0}) (a : Spec R ⟶ Y)
    (P : ∀ face : Fin 3, Presentations f (splitFaceLines n N j B A face) R a) :
    S.comparison R a P = T.comparison R a P := by
  let K := S.freeCover R a
  let := K.algebra
  have := K.localization
  have := K.openMap
  apply Iso.ext
  refine hom_ext_of_cover K.ring K.element K.map K.map_normalized K.cover _ _ fun c => ?_
  let H : DeterminantPullbackCoherence.Coherence.{0} := coherence
  obtain ⟨D⟩ := nonempty_derivedComparison (K.map c)
  let U := WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants.scalarTensorSources (K.map c)
  let P' (face : Fin 3) := tensorSharedPresentations f n (K.presentation c) K.source face
  have hS := S.scalar (K.map c) a _ rfl P P' H D (K.faithful c) U
  have hT := T.scalar (K.map c) a _ rfl P P' H D (K.faithful c) U
  rw [comparison_eq_of_bases I f n C N j B A e S T _ _ P' (K.presentation c) K.source
    (K.faithful c) (K.bases c)] at hS
  exact (cancel_mono _).1 (hS.symm.trans hT)

end WantedExt.AlgebraicGeometry.DeligneCubicalModels
