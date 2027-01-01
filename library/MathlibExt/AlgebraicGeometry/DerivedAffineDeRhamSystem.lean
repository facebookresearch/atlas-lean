/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
import MathlibExt.AlgebraicGeometry.DerivedAffineDeRhamModel
import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.CofibrantHomotopyInverse
import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedChainHomotopy
import MathlibExt.RingTheory.Kaehler.DeRhamDifferential
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# The affine de Rham system

Apply exterior powers of Kähler differentials degreewise to the replacement algebra,
then normalize and shift each weight. On cofibrant algebras, a weak equivalence has a
right inverse up to simplicial homotopy, as does that right inverse. After normalization
these two homotopies give inverse maps on homology.

## References

* [Pantev, Toën, Vaquié and Vezzosi, *Shifted symplectic structures* (§1.1)][PTVVShiftedSymplectic]
-/

noncomputable section

open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial ZeroObject
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.CategoryTheory.DGModelContracts
open KaehlerDifferential.DeRham
open MathlibExt.DeRhamSource.KaehlerDifferential (deRhamDifferential deRhamDifferential_unique)

universe u

namespace AffineDeRham

variable {k : Type u} [CommRing k]

private abbrev formObj (p : ℕ) (B : CommAlgCat.{u} k) :=
  ModuleCat.of k (Forms k B p)

private def pull {B C : CommAlgCat.{u} k} (f : B ⟶ C) (p : ℕ) : formObj p B ⟶ formObj p C :=
  let _alg : Algebra B C := f.hom.toAlgebra
  let _tower : IsScalarTower k B C := IsScalarTower.of_algHom f.hom
  ModuleCat.ofHom ((formsMap k B C p).restrictScalars k)

private theorem pull_generator {B C : CommAlgCat.{u} k} (f : B ⟶ C) (p : ℕ) (a : B)
    (x : Fin p → B) : pull f p (a • differentialForm k B p x) =
      f a • differentialForm k C p (fun i ↦ f (x i)) := by
  let _alg : Algebra B C := f.hom.toAlgebra
  let _tower : IsScalarTower k B C := IsScalarTower.of_algHom f.hom
  exact formsMap_smul_differentialForm k B C p a x

private theorem form_ext {B : CommAlgCat.{u} k} {p : ℕ} {T : ModuleCat.{u} k}
    {f g : formObj p B ⟶ T} (h : ∀ (a : B) (x : Fin p → B),
      f (a • differentialForm k B p x) = g (a • differentialForm k B p x)) : f = g := by
  apply ModuleCat.hom_ext
  exact LinearMap.toAddMonoidHom_injective
    (additive_ext_differentialForms k B p _ _ h)

private def formFunctor (k : Type u) [CommRing k] (p : ℕ) : CommAlgCat.{u} k ⥤ ModuleCat.{u} k where
  obj := formObj p
  map f := pull f p
  map_id B := form_ext fun a x ↦ pull_generator (𝟙 B) p a x
  map_comp f g := by
    apply form_ext
    intro a x
    rw [ModuleCat.comp_apply, pull_generator, pull_generator, pull_generator]
    rfl

private theorem source_d (B : CommAlgCat.{u} k) (p : ℕ) :
    differential k B p = deRhamDifferential p := by
  apply deRhamDifferential_unique
  intro b
  rw [differential_smul_differentials]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

private def formD (k : Type u) [CommRing k] (p : ℕ) : formFunctor k p ⟶ formFunctor k (p + 1) where
  app B := ModuleCat.ofHom (differential k B p)
  naturality {B C} f := by
    let _alg : Algebra B C := f.hom.toAlgebra
    let _tower : IsScalarTower k B C := IsScalarTower.of_algHom f.hom
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x ↦ (differential_naturality k B C p x).symm

private def simplicialForms (A : SAlg k) : SimplicialDRModel A where
  forms p := A ⋙ formFunctor k p
  termIso _ _ := Iso.refl _
  map_generator p _ _ f b := pull_generator (A.map f) p (b 0) (fun i ↦ b i.succ)
  differential p := Functor.whiskerLeft A (formD k p)
  differential_eq p n := by
    change ModuleCat.ofHom (differential k (A.obj n) p) ≫ 𝟙 _ = 𝟙 _ ≫ termDifferential A p n
    rw [Category.comp_id, Category.id_comp, source_d]
    rfl

private def simplicialMap {A B : SAlg k} (f : A ⟶ B) :
    SimplicialDRMap (simplicialForms A) (simplicialForms B) f where
  map p := Functor.whiskerRight f (formFunctor k p)
  generator p n b := pull_generator (f.app n) p (b 0) (fun i ↦ b i.succ)
  differential p := by
    apply NatTrans.ext
    funext n
    exact ((formD k p).naturality (f.app n)).symm

private abbrev norm := normalizedMooreComplex (ModuleCat.{u} k) ⋙
  (ComplexShape.embeddingUpIntLE 0).extendFunctor _

private theorem norm_comm {A B : SAlg k} (f : A ⟶ B) (p : ℕ) :
    normalizedDifferential (simplicialForms A) p ≫ normalizedFormMap (simplicialMap f) (p + 1) =
      normalizedFormMap (simplicialMap f) p ≫ normalizedDifferential (simplicialForms B) p := by
  exact ((norm (k := k)).map_comp _ _).symm.trans
    ((congrArg (norm (k := k)).map ((simplicialMap f).differential p)).trans
      ((norm (k := k)).map_comp _ _))

-- The interval homotopy on underlying sets gives prism identities for the algebra maps
-- because the forgetful functor is faithful.
private def prism {A B : SAlg k} {f g : A ⟶ B} (H : MappingPath.Homotopy f g) :
    SimplicialObject.Homotopy f g := by
  let U := underlying k
  let S : SSet.Homotopy (U.map f) (U.map g) := {
    h := H.underMap
    h₀ := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact ConcreteCategory.congr_hom (H.zero n) x
    h₁ := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      exact ConcreteCategory.congr_hom (H.one n) x
    rel := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      exact False.elim z.1.property }
  let P := S.toSimplicialObjectHomotopy
  exact {
    h := fun i ↦ A.σ i ≫ H.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc)
    h_zero_comp_δ_zero := fun n ↦ (forget (CommAlgCat k)).map_injective (P.h_zero_comp_δ_zero n)
    h_last_comp_δ_last := fun n ↦ (forget (CommAlgCat k)).map_injective (P.h_last_comp_δ_last n)
    h_succ_comp_δ_castSucc_of_lt := fun i j h ↦ (forget (CommAlgCat k)).map_injective
      (P.h_succ_comp_δ_castSucc_of_lt i j h)
    h_succ_comp_δ_castSucc_succ := fun j ↦ (forget (CommAlgCat k)).map_injective
      (P.h_succ_comp_δ_castSucc_succ j)
    h_castSucc_comp_δ_succ_of_lt := fun i j h ↦ (forget (CommAlgCat k)).map_injective
      (P.h_castSucc_comp_δ_succ_of_lt i j h)
    h_comp_σ_castSucc_of_le := fun i j h ↦ (forget (CommAlgCat k)).map_injective
      (P.h_comp_σ_castSucc_of_le i j h)
    h_comp_σ_succ_of_lt := fun i j h ↦ (forget (CommAlgCat k)).map_injective
      (P.h_comp_σ_succ_of_lt i j h) }

private abbrev shiftedFunctor (F : CommAlgCat.{u} k ⥤ ModuleCat.{u} k) (p : ℤ) :=
  (SimplicialObject.whiskering _ _).obj F ⋙ normalizedMooreComplex _ ⋙
    (ComplexShape.embeddingUpIntLE 0).extendFunctor _ ⋙
    CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) p

private theorem homology_right_inverse (F : CommAlgCat.{u} k ⥤ ModuleCat.{u} k) (p i : ℤ)
    {A B : SAlg k} (f : A ⟶ B) (g : B ⟶ A) (H : MappingPath.Homotopy (g ≫ f) (𝟙 B)) :
    let T := shiftedFunctor F p ⋙ HomologicalComplex.homologyFunctor _ _ i
    T.map g ≫ T.map f = 𝟙 _ := by
  let T := shiftedFunctor F p ⋙ HomologicalComplex.homologyFunctor _ _ i
  change T.map g ≫ T.map f = 𝟙 _
  rw [← T.map_comp, ← T.map_id]
  exact ((((prism H).whiskerRight F).toNormalizedChainHomotopy.extend
    (ComplexShape.embeddingUpIntLE 0)).shift p).homologyMap_eq i

private theorem quasiIso_of_cofibrant (F : CommAlgCat.{u} k ⥤ ModuleCat.{u} k) (p : ℤ)
    {A B : SAlg k} (f : A ⟶ B) (hf : AlgebraWeakEquivalence f)
    (hA : IsAlgebraCofibrant A) (hB : IsAlgebraCofibrant B) :
    QuasiIso ((shiftedFunctor F p).map f) := by
  obtain ⟨g, hg, ⟨H⟩⟩ := MappingPath.right_inverse_up_to_homotopy f hf hB
  obtain ⟨l, _hl, ⟨K⟩⟩ := MappingPath.right_inverse_up_to_homotopy g hg hA
  refine ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  let T := shiftedFunctor F p ⋙ HomologicalComplex.homologyFunctor _ _ i
  have hgf : T.map g ≫ T.map f = 𝟙 _ := homology_right_inverse F p i f g H
  have hlg : T.map l ≫ T.map g = 𝟙 _ := homology_right_inverse F p i g l K
  have hfl : T.map f = T.map l := by
    calc
      T.map f = (T.map l ≫ T.map g) ≫ T.map f := by rw [hlg, Category.id_comp]
      _ = T.map l := by rw [Category.assoc, hgf, Category.comp_id]
  change IsIso (T.map f)
  exact ⟨T.map g, (congrArg (· ≫ T.map g) hfl).trans hlg, hgf⟩

private abbrev model (Q : AlgebraReplacementFunctor k) (A : SAlg k) :=
  derived_affine_deRham_model k Q A (simplicialForms (Q.functor.obj A))

private def mappedWeight (Q : AlgebraReplacementFunctor k) {A B : SAlg k} (f : A ⟶ B) (w : ℤ) :
    (model Q A).graded.weight w ⟶ (model Q B).graded.weight w :=
  match w with
  | .ofNat p => (shiftedFunctor (formFunctor k p) (p : ℤ)).map (Q.functor.map f)
  | .negSucc _ => 0

private theorem mixed_naturality {A B : SAlg k} (f : A ⟶ B) (p : ℕ) (a b : ℤ)
    (h : a + (-1 : ℤ) = b) :
    mixedComponent (simplicialForms A) p a b h ≫
        ((normalizedFormMap (simplicialMap f) (p + 1))⟦((p + 1 : ℕ) : ℤ)⟧').f b =
      ((normalizedFormMap (simplicialMap f) p)⟦(p : ℤ)⟧').f a ≫
        mixedComponent (simplicialForms B) p a b h := by
  simp only [mixedComponent, CochainComplex.shiftFunctor_obj_X', CochainComplex.shiftFunctor_obj_X,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
    Category.id_comp, CochainComplex.shiftFunctor_map_f', Category.assoc]
  rw [← HomologicalComplex.XIsoOfEq_inv_naturality, ← Category.assoc, ← HomologicalComplex.comp_f,
    norm_comm, HomologicalComplex.comp_f, Category.assoc]

private def modelMap (Q : AlgebraReplacementFunctor k) {A B : SAlg k} (f : A ⟶ B) :
    AffineDRMap (model Q A) (model Q B) f (simplicialMap (Q.functor.map f)) where
  map := {
    map := mappedWeight Q f
    epsilon := by
      rintro (p | n) a b h
      · exact mixed_naturality (Q.functor.map f) p a b h
      · exact ((HomologicalComplex.eval _ _ a).map_isZero
          ((model Q A).negative (.negSucc n) (Int.negSucc_lt_zero n))).eq_of_src _ _ }
  weight_eq p := by
    let m := (normalizedFormMap (simplicialMap (Q.functor.map f)) p)⟦(p : ℤ)⟧'
    exact (Category.comp_id m).trans (Category.id_comp m).symm

private def affineFunctor (Q : AlgebraReplacementFunctor k) : SAlg k ⥤ GradedMixed k where
  obj A := (model Q A).graded
  map f := (modelMap Q f).map
  map_id A := by
    apply mixedMap_ext
    rintro (p | n)
    · exact (Q.functor ⋙ shiftedFunctor (formFunctor k p) (p : ℤ)).map_id A
    · exact (Limits.isZero_zero _).eq_of_src _ _
  map_comp f g := by
    apply mixedMap_ext
    rintro (p | n)
    · exact (Q.functor ⋙ shiftedFunctor (formFunctor k p) (p : ℤ)).map_comp f g
    · exact (Limits.isZero_zero _).eq_of_src _ _

end AffineDeRham

open AffineDeRham in
/-- Assemble the actual generator-normalized homotopy-invariant affine DR functor. -/
public noncomputable def derived_affine_deRham_system (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) : AffineDRSystem Q where
  functor := affineFunctor Q
  forms A := simplicialForms (Q.functor.obj A)
  model := model Q
  object_eq _ := rfl
  simplicial_map _ _ f := simplicialMap (Q.functor.map f)
  map_model _ _ f := modelMap Q f
  map_eq _ _ _ := HEq.rfl
  homotopy_invariant A B f hf := by
    rintro (p | n)
    · exact quasiIso_of_cofibrant (formFunctor k p) (p : ℤ) (Q.functor.map f)
        (replacement_map_weak Q f hf) (Q.cofibrant A) (Q.cofibrant B)
    · change QuasiIso (0 : (0 : Cochains k) ⟶ 0)
      exact quasiIso_of_isIso _

end
