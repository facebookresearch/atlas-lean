/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.PointwiseLeftDerived
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import MathlibExt.Algebra.Homology.CellularResolution

/-!
# Complexes that are K-projective relative to a family of objects

Let `E` be a family of objects of a preadditive category `C`. A cochain complex `K` in `C` is
acyclic relative to `E` (`CochainComplex.IsHomAcyclic`) if the complexes of abelian groups
`Hom(E i, K)` are acyclic. A cochain complex `P` is K-projective relative to `E`
(`CochainComplex.IsRelativelyKProjective`) if every morphism from `P` to a complex that is acyclic
relative to `E` is homotopic to zero.

## Main results

* `CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective`: if `C` is a Grothendieck
  abelian category and `E` is a small separating family, then an additive functor defined on `C`
  has a total left derived functor on unbounded complexes as soon as it sends the acyclic
  complexes that are K-projective relative to `E` to acyclic complexes.
* `CochainComplex.IsRelativelyKProjective.exists_d_comp_eq`: an exactness property of the
  morphisms from a relatively K-projective complex to an object in the image of a right adjoint.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex Opposite MathlibExt.CellularResolution
open MathlibExt.RightDerivedKInjective (quasiIso_iff_acyclic_mappingCone)

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C]

section Definitions

variable [Preadditive C] {ι : Type*}

/-- A cochain complex `K` in a preadditive category is acyclic relative to a family `E` of objects
if, for every index `i`, the cochain complex of abelian groups `Hom(E i, K)` is acyclic. -/
def IsHomAcyclic (E : ι → C) (K : CochainComplex C ℤ) : Prop :=
  ∀ i, (((preadditiveCoyoneda.obj (op (E i))).mapHomologicalComplex (.up ℤ)).obj K).Acyclic

/-- A cochain complex `K` in a preadditive category is acyclic relative to a family `E` of objects
if and only if, for all `i` and `n`, every morphism from `E i` to `K.X (n + 1)` that is killed by
the differential factors through the differential `K.d n (n + 1)`. -/
lemma isHomAcyclic_iff (E : ι → C) (K : CochainComplex C ℤ) :
    IsHomAcyclic E K ↔ ∀ (i : ι) (n : ℤ) (z : E i ⟶ K.X (n + 1)),
      z ≫ K.d (n + 1) (n + 1 + 1) = 0 → ∃ y : E i ⟶ K.X n, y ≫ K.d n (n + 1) = z := by
  have h (i : ι) (n : ℤ) := exactAt_iff'
    (((preadditiveCoyoneda.obj (op (E i))).mapHomologicalComplex (.up ℤ)).obj K)
    n (n + 1) (n + 1 + 1) (by simp) (by simp)
  constructor
  · exact fun hK i n ↦ (ShortComplex.ab_exact_iff _).1 ((h i n).1 (hK i (n + 1)))
  · intro hK i m
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    exact (h i n).2 ((ShortComplex.ab_exact_iff _).2 (hK i n))

/-- A cochain complex `P` in a preadditive category is K-projective relative to a family `E` of
objects if every morphism from `P` to a cochain complex that is acyclic relative to `E` is homotopic
to zero. -/
def IsRelativelyKProjective (E : ι → C) : ObjectProperty (CochainComplex C ℤ) :=
  fun P ↦ ∀ ⦃K : CochainComplex C ℤ⦄ (f : P ⟶ K), IsHomAcyclic E K → Nonempty (Homotopy f 0)

/-- The morphism of complexes given by the unit of an adjunction. -/
private def unitMap {D : Type*} [Category* D] [Preadditive D] {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [G.Additive] (adj : F ⊣ G) (P : CochainComplex C ℤ) :
    P ⟶ ((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj P where
  f n := adj.unit.app (P.X n)
  comm' i j _ := (adj.unit.naturality (P.d i j)).symm

/-- Let `F ⊣ G` be an adjunction between additive functors and let `P` be a cochain complex that is
K-projective relative to a family `E` of objects. If the complex `G(F(P))` is acyclic relative to
`E`, then every morphism from `P.X n` to an object `G.obj X` that is killed by the differential
into `P.X n` factors through the differential out of `P.X n`. -/
theorem IsRelativelyKProjective.exists_d_comp_eq {D : Type*} [Category* D] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G) {E : ι → C}
    {P : CochainComplex C ℤ} (hP : IsRelativelyKProjective E P)
    (hP' : IsHomAcyclic E (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj P))
    {m n k : ℤ} (hmn : m + 1 = n) (hnk : n + 1 = k) {X : D} (v : P.X n ⟶ G.obj X)
    (hv : P.d m n ≫ v = 0) : ∃ w : P.X k ⟶ G.obj X, P.d n k ≫ w = v := by
  obtain ⟨h⟩ := hP (unitMap adj P) hP'
  let v' := (adj.homEquiv _ _).symm v
  have hv' : F.map (P.d m n) ≫ v' = 0 := by
    rw [← Adjunction.homEquiv_naturality_left_symm, hv, Adjunction.homEquiv_counit, F.map_zero,
      zero_comp]
  have h₁ := h.comm n
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n k from hnk),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel m n from hmn)] at h₁
  have h₂ : v = (unitMap adj P).f n ≫ G.map v' :=
    ((adj.homEquiv _ _).apply_symm_apply v).symm.trans (adj.homEquiv_unit _ _ _)
  have h₃ : G.map (F.map (P.d m n)) ≫ G.map v' = 0 := by rw [← G.map_comp, hv', G.map_zero]
  refine ⟨h.hom k n ≫ G.map v', ?_⟩
  conv_rhs => rw [h₂, h₁]
  simp [h₃]

end Definitions

variable [Abelian C]

section Orthogonal

variable {ι : Type*} (E : ι → C)

/-- The class of complexes acyclic relative to `E`, in the homotopy category. -/
private def homAcyclic : ObjectProperty (HomotopyCategory C (.up ℤ)) := fun K ↦
  ∀ i, (HomotopyCategory.subcategoryAcyclic AddCommGrpCat.{v}).inverseImage
    ((preadditiveCoyoneda.obj (op (E i))).mapHomotopyCategory (.up ℤ)) K

private instance instIsStableUnderShiftHomAcyclic : (homAcyclic E).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hK i ↦ ObjectProperty.le_shift _ n _ (hK i)⟩

private lemma homAcyclic_quotient_iff (K : CochainComplex C ℤ) :
    homAcyclic E ((HomotopyCategory.quotient _ _).obj K) ↔ IsHomAcyclic E K :=
  forall_congr' fun _ ↦ HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _

private lemma isRelativelyKProjective_iff (P : CochainComplex C ℤ) :
    IsRelativelyKProjective E P ↔
      (homAcyclic E).leftOrthogonal ((HomotopyCategory.quotient _ _).obj P) := by
  constructor
  · intro hP K f hK
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    obtain ⟨h⟩ := hP f ((homAcyclic_quotient_iff E K).1 hK)
    rw [HomotopyCategory.eq_of_homotopy f 0 h, Functor.map_zero]
  · exact fun hP K f hK ↦ ⟨HomotopyCategory.homotopyOfEq _ _
      ((hP _ ((homAcyclic_quotient_iff E K).2 hK)).trans (Functor.map_zero _ _ _).symm)⟩

variable {E} in
private lemma IsRelativelyKProjective.mappingCone {P₁ P₂ : CochainComplex C ℤ} (f : P₁ ⟶ P₂)
    (h₁ : IsRelativelyKProjective E P₁) (h₂ : IsRelativelyKProjective E P₂) :
    IsRelativelyKProjective E (mappingCone f) := by
  rw [isRelativelyKProjective_iff] at h₁ h₂ ⊢
  exact (homAcyclic E).leftOrthogonal.ext_of_isTriangulatedClosed₃ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) h₁ h₂

end Orthogonal

section Generators

variable {ι : Type w} (E : ι → C)

open HomComplex in
private lemma gens_rlp_fst {K : CochainComplex C ℤ} (hK : IsHomAcyclic E K) :
    (gens E).rlp (mappingCocone.fst (𝟙 K)) := by
  rw [isHomAcyclic_iff] at hK
  refine rlp_of_exists_lift fun i n z x hz hx ↦ ?_
  rw [show n + 2 = n + 1 + 1 by lia] at hz
  have hinr (p q r : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r) :
      (mappingCocone.inr (𝟙 K)).1.v p q hpq ≫ (mappingCocone (𝟙 K)).d q r =
        - K.d p q ≫ (mappingCocone.inr (𝟙 K)).1.v q r hqr := by
    have h := Cochain.congr_v ((mappingCocone.inr (𝟙 K)).δ_eq_zero 2) p r (by lia)
    rw [δ_v 1 2 rfl _ p r (by lia) q q (by lia) hpq] at h
    simpa [Int.negOnePow_even 2 ⟨1, rfl⟩, add_eq_zero_iff_eq_neg] using h
  let w := z - x ≫ (mappingCocone.inl (𝟙 K)).v n n (add_zero n) ≫ (mappingCocone (𝟙 K)).d n (n + 1)
  have hw₁ : w ≫ (mappingCocone.fst (𝟙 K)).f (n + 1) = 0 := by
    dsimp only [w]
    rw [Preadditive.sub_comp, hx]
    simp only [Category.assoc, ← (mappingCocone.fst (𝟙 K)).comm,
      mappingCocone.inl_v_fst_f_assoc, sub_self]
  have hw₂ : w ≫ (mappingCocone (𝟙 K)).d (n + 1) (n + 1 + 1) = 0 := by
    simp [w, hz]
  have hw₃ : w = (w ≫ (mappingCocone.snd (𝟙 K)).v (n + 1) n (by lia)) ≫
      (mappingCocone.inr (𝟙 K)).1.v n (n + 1) rfl := by
    conv_lhs => rw [← Category.comp_id w, ← mappingCocone.id_X (𝟙 K) (n + 1) n (by lia)]
    simp [reassoc_of% hw₁]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨c, hc⟩ := hK i m (w ≫ (mappingCocone.snd (𝟙 K)).v (m + 1 + 1) (m + 1) (by lia)) (by
    have h := hw₂
    rw [hw₃, Category.assoc, hinr _ _ _ rfl rfl] at h
    have h' := h =≫ (mappingCocone.snd (𝟙 K)).v (m + 1 + 1 + 1) (m + 1 + 1) (by lia)
    simpa using h')
  refine ⟨x ≫ (mappingCocone.inl (𝟙 K)).v (m + 1) (m + 1) (add_zero _) -
    c ≫ (mappingCocone.inr (𝟙 K)).1.v m (m + 1) rfl, ?_, ?_⟩
  · have : (c ≫ (mappingCocone.inr (𝟙 K)).1.v m (m + 1) rfl) ≫
        (mappingCocone (𝟙 K)).d (m + 1) (m + 1 + 1) = - w := by
      rw [Category.assoc, hinr _ _ _ rfl rfl, hw₃, ← hc]
      simp
    rw [Preadditive.sub_comp, this]
    simp [w]
  · simp

open HomComplex in
private lemma isRelativelyKProjective_of_cell {P : CochainComplex C ℤ} (hP : Cell E P) :
    IsRelativelyKProjective E P := by
  intro K g hK
  have := hP _ (gens_rlp_fst E hK)
  have sq : CommSq 0 0 (mappingCocone.fst (𝟙 K)) g := ⟨(isZero_zero _).eq_of_src _ _⟩
  have h : Homotopy (mappingCocone.fst (𝟙 K)) 0 := (Cochain.equivHomotopy _ _).symm
    ⟨- mappingCocone.descCochain (𝟙 K) 0 (Cochain.ofHom (𝟙 K)) (by simp), by
      rw [δ_neg, mappingCocone.δ_descCochain _ _ _ _ 1 (by simp)]
      simp⟩
  exact ⟨(Homotopy.ofEq sq.fac_right.symm).trans ((h.compLeft sq.lift).trans (.ofEq comp_zero))⟩

variable {E} (hE : (ObjectProperty.ofObj E).IsSeparating)

include hE in
private lemma epi_of_forall_lift {X Y : C} (p : X ⟶ Y)
    (hp : ∀ i (y : E i ⟶ Y), ∃ x, x ≫ p = y) : Epi p := by
  rw [Preadditive.epi_iff_cancel_zero]
  intro Z g hg
  apply hE
  rintro _ ⟨i⟩ y
  obtain ⟨x, rfl⟩ := hp i y
  simp [hg]

end Generators

section LeftDerived

variable {ι : Type w} (E : ι → C) [IsGrothendieckAbelian.{w} C]

/-- The inclusion of the relatively K-projective complexes, with the quasi-isomorphisms. -/
private def localizerMorphism :
    LocalizerMorphism ((quasiIso C (.up ℤ)).inverseImage (IsRelativelyKProjective E).ι)
      (quasiIso C (.up ℤ)) where
  functor := (IsRelativelyKProjective E).ι
  map := le_rfl

variable {E} (hE : (ObjectProperty.ofObj E).IsSeparating)

include hE in
private lemma isLeftDerivabilityStructure_localizerMorphism :
    (localizerMorphism E).IsLeftDerivabilityStructure := by
  rw [LocalizerMorphism.isLeftDerivabilityStructure_iff_op]
  have : (localizerMorphism E).op.functor.Full :=
    inferInstanceAs (IsRelativelyKProjective E).ι.op.Full
  have : (localizerMorphism E).op.functor.Faithful :=
    inferInstanceAs (IsRelativelyKProjective E).ι.op.Faithful
  exact (localizerMorphism E).op.isRightDerivabilityStructure_of_functorial_resolutions
    (ρ := ((IsRelativelyKProjective E).lift (res E)
      fun K ↦ isRelativelyKProjective_of_cell E (cell_res E K)).op)
    (NatTrans.op (ρ E)) (fun _ ↦ quasiIso_ρ E (epi_of_forall_lift hE) _) rfl

include hE in
/-- Let `C` be a Grothendieck abelian category with a small separating family `E`, and let
`T : C ⥤ D` be an additive functor to an abelian category. If `T` sends every acyclic cochain
complex that is K-projective relative to `E` to an acyclic cochain complex, then `T` has a total
left derived functor on unbounded cochain complexes: the functor `K ↦ T(K)` from cochain complexes
in `C` to the derived category of `D` has a left derived functor with respect to the
quasi-isomorphisms. -/
theorem hasLeftDerivedFunctor_of_isRelativelyKProjective {D : Type*} [Category* D] [Abelian D]
    [HasDerivedCategory D] (T : C ⥤ D) [T.Additive]
    (hT : ∀ P : CochainComplex C ℤ, IsRelativelyKProjective E P → P.Acyclic →
      ((T.mapHomologicalComplex (.up ℤ)).obj P).Acyclic) :
    (T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
      (quasiIso C (.up ℤ)) := by
  have := isLeftDerivabilityStructure_localizerMorphism hE
  have h : ((quasiIso C (.up ℤ)).inverseImage (IsRelativelyKProjective E).ι).IsInvertedBy
      ((localizerMorphism E).functor ⋙ T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
    intro P₁ P₂ f hf
    change IsIso (DerivedCategory.Q.map ((T.mapHomologicalComplex (.up ℤ)).map f.hom))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff_acyclic_mappingCone]
    exact fun n ↦ (hT _ (P₁.property.mappingCone f.hom P₂.property)
      ((quasiIso_iff_acyclic_mappingCone _).1 hf) n).of_iso
        (mappingCone.mapHomologicalComplexIso f.hom T)
  have := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ h
  have := ((localizerMorphism E).hasPointwiseLeftDerivedFunctor_iff_of_isLeftDerivabilityStructure
    (T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)).2 this
  infer_instance

end LeftDerived

end CochainComplex
