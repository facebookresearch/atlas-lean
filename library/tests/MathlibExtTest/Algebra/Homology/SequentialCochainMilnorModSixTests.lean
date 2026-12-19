/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModels
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A native constant cochain Milnor model with a noninvertible coefficient map

Place `ZMod 6` in degree one by the native single-complex functor and take
its native constant inverse tower. Identity bonding maps have their
literal degreewise sections, and the original single complex is a
limiting cone point. Its canonical Milnor sequence therefore has that
actual homology object in the middle.

Multiplication by three is an actual morphism of the original complexes
and towers. It sends the nonzero class one to the nonzero class three and
kills the nonzero class two. The coefficient map is not monic on homology
and is not a quasi-isomorphism. No class, comparison or model outcome is
an input hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits Opposite HomologicalComplex

namespace SequentialCochainMilnorModSixTests

abbrev C := AddCommGrpCat.{0}
abbrev G : C := AddCommGrpCat.of (ZMod 6)
abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 1).obj G
abbrev T : ℕᵒᵖ ⥤ CochainComplex C ℤ := (Functor.const ℕᵒᵖ).obj K

/-- The actual original single complex is the point of its native constant cone. -/
def originalCone : Cone T := Cone.mk K (𝟙 T)

/-- Constant-cone compatibility with the original maps to level zero
proves the original constant cone is limiting. -/
def originalConeIsLimit : IsLimit originalCone where
  lift c := c.π.app (op 0)
  fac c j := by
    rcases j with ⟨n⟩
    simpa only [originalCone, T, Functor.const_obj_map, NatTrans.id_app,
      Category.comp_id, Category.id_comp] using
      (c.w (homOfLE (Nat.zero_le n)).op).symm
  uniq c f hf := by
    simpa only [originalCone, NatTrans.id_app, Category.comp_id] using hf (op 0)

local instance : HasLimit T := HasLimit.mk ⟨originalCone, originalConeIsLimit⟩

/-- The original bonding maps have literal identity sections in every degree. -/
def degreeSection (n : ℕ) (i : ℤ) :
    (T.obj (op n)).X i ⟶ (T.obj (op (n + 1))).X i := 𝟙 _

/-- These are sections of the actual original cochain bonding maps. -/
theorem degreeSection_comp_bonding (n : ℕ) (i : ℤ) :
    degreeSection n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  simp only [degreeSection, T, Functor.const_obj_map, HomologicalComplex.id_f,
    Category.id_comp]

/-- The actual native Milnor sequence on the original single-complex point. -/
def originalMilnor : ShortComplex C :=
  sequentialCochainMilnorOriginal T degreeSection degreeSection_comp_bonding
    originalCone originalConeIsLimit 1

/-- The original model has the proved native Milnor short exact sequence. -/
theorem originalMilnor_shortExact : originalMilnor.ShortExact :=
  sequentialCochainMilnorOriginal_shortExact T degreeSection degreeSection_comp_bonding
    originalCone originalConeIsLimit 1

/-- Identity bonding of the actual constant homology tower gives its
constructed Roos difference section. -/
theorem homologyDifference_epi (i : ℤ) :
    Epi (sequentialDifference (sequentialCochainHomologyTower T i)) :=
  sequentialDifference_epi_of_sections (sequentialCochainHomologyTower T i)
    (fun _ => 𝟙 _) (by
      intro n
      simp only [sequentialCochainHomologyTower, Functor.comp_map, T,
        Functor.const_obj_map, homologyMap_id, Category.id_comp])

/-- The actual constant homology tower has zero concrete lim¹,
earned from its original identity bonding maps. -/
theorem homologyLimOne_isZero (i : ℤ) :
    IsZero (sequentialLimOne (sequentialCochainHomologyTower T i)) := by
  letI := homologyDifference_epi i
  exact isZero_sequentialLimOne_of_epi _

/-- The original-point Milnor right map is an isomorphism in this
actual native constant model. -/
theorem originalMilnor_g_isIso : IsIso originalMilnor.g :=
  originalMilnor_shortExact.isIso_g_iff.2 (homologyLimOne_isZero 0)

/-- Native homology identifies the original middle object with its actual coefficient group. -/
def originalHomologyIso : K.homology 1 ≅ G :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 1 G

/-- An actual homology class of the original native single complex. -/
def originalClass (x : ZMod 6) : K.homology 1 := originalHomologyIso.inv x

/-- The native homology reader gives the original coefficient back. -/
@[simp]
theorem originalClass_read (x : ZMod 6) : originalHomologyIso.hom (originalClass x) = x :=
  ConcreteCategory.congr_hom originalHomologyIso.inv_hom_id x

/-- A nonzero coefficient gives a nonzero actual original homology class. -/
theorem originalClass_ne_zero (x : ZMod 6) (hx : x ≠ 0) : originalClass x ≠ 0 := by
  intro h
  have h' := congrArg originalHomologyIso.hom h
  exact hx (by simpa only [originalClass_read, map_zero] using h')

/-- The original unit class is nonzero. -/
theorem originalClass_one_ne_zero : originalClass 1 ≠ 0 :=
  originalClass_ne_zero 1 (by norm_num)

/-- The original class two is also nonzero. -/
theorem originalClass_two_ne_zero : originalClass 2 ≠ 0 :=
  originalClass_ne_zero 2 (by norm_num)

/-- The original class three is also nonzero. -/
theorem originalClass_three_ne_zero : originalClass 3 ≠ 0 :=
  originalClass_ne_zero 3 (by norm_num)

/-- The actual original Milnor right map detects the nonzero unit class. -/
theorem originalMilnor_g_one_ne_zero : originalMilnor.g (originalClass 1) ≠ 0 := by
  letI := originalMilnor_g_isIso
  intro h
  exact originalClass_one_ne_zero
    (AddCommGrpCat.injective_of_mono originalMilnor.g (h.trans (map_zero _).symm))

/-- It also detects the original nonzero class later killed by the
noninvertible coefficient transformation. -/
theorem originalMilnor_g_two_ne_zero : originalMilnor.g (originalClass 2) ≠ 0 := by
  letI := originalMilnor_g_isIso
  intro h
  exact originalClass_two_ne_zero
    (AddCommGrpCat.injective_of_mono originalMilnor.g (h.trans (map_zero _).symm))

/-- The actual multiplication-by-three coefficient morphism. -/
def triple : G ⟶ G := AddCommGrpCat.ofHom (3 • AddMonoidHom.id (ZMod 6))

/-- The original coefficient morphism has its literal multiplication value. -/
@[simp]
theorem triple_apply (x : ZMod 6) : triple x = (3 : ℕ) • x := rfl

/-- The native single-complex morphism induced by the actual coefficient map. -/
def tripleComplex : K ⟶ K := (HomologicalComplex.single C (ComplexShape.up ℤ) 1).map triple

/-- Native single homology naturality retains the original coefficient action. -/
theorem tripleComplex_class (x : ZMod 6) :
    homologyMap tripleComplex 1 (originalClass x) = originalClass ((3 : ℕ) • x) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.singleObjHomologySelfIso_inv_naturality
      (ComplexShape.up ℤ) 1 triple) x
  simpa only [originalClass, originalHomologyIso, tripleComplex, triple_apply] using h

/-- The actual coefficient map sends the original unit class to class three. -/
theorem tripleComplex_one : homologyMap tripleComplex 1 (originalClass 1) = originalClass 3 := by
  exact (tripleComplex_class 1).trans (congrArg originalClass
    (by norm_num [nsmul_eq_mul] : (3 : ℕ) • (1 : ZMod 6) = 3))

/-- That original unit image is nonzero. -/
theorem tripleComplex_one_ne_zero : homologyMap tripleComplex 1 (originalClass 1) ≠ 0 := by
  rw [tripleComplex_one]
  exact originalClass_three_ne_zero

/-- The same actual coefficient map kills the original nonzero class two. -/
theorem tripleComplex_two : homologyMap tripleComplex 1 (originalClass 2) = 0 := by
  have h : (3 : ℕ) • (2 : ZMod 6) = 0 := by norm_num [nsmul_eq_mul]
  exact (tripleComplex_class 2).trans
    ((congrArg originalClass h).trans (map_zero originalHomologyIso.inv))

/-- The original degree-one homology map is not monic. -/
theorem tripleComplex_homology_not_mono : ¬ Mono (homologyMap tripleComplex 1) := by
  intro h
  letI := h
  have hx := AddCommGrpCat.injective_of_mono (homologyMap tripleComplex 1)
    (tripleComplex_two.trans (map_zero _).symm)
  exact originalClass_two_ne_zero hx

/-- The actual original coefficient morphism is not a quasi-isomorphism. -/
theorem tripleComplex_not_quasiIso : ¬ QuasiIso tripleComplex := by
  intro h
  letI := h
  haveI : IsIso (homologyMap tripleComplex 1) :=
    (quasiIsoAt_iff_isIso_homologyMap tripleComplex 1).1 inferInstance
  exact tripleComplex_homology_not_mono inferInstance

/-- The actual morphism of original constant towers. -/
def tripleTower : T ⟶ T := (Functor.const ℕᵒᵖ).map tripleComplex

/-- The actual induced original-point coefficient map, transported only
by the earned limiting-point comparison. -/
def originalLimitTriple : K ⟶ K :=
  (sequentialCochainOriginalLimitIso T originalCone originalConeIsLimit).hom ≫
    limMap tripleTower ≫
      (sequentialCochainOriginalLimitIso T originalCone originalConeIsLimit).inv

/-- The native cochain limit map is the original single-complex coefficient map. -/
theorem originalLimitTriple_eq : originalLimitTriple = tripleComplex := by
  apply (cancel_mono
    (sequentialCochainOriginalLimitIso T originalCone originalConeIsLimit).hom).1
  simp only [originalLimitTriple, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply limit.hom_ext
  rintro ⟨n⟩
  simp only [Category.assoc, limMap_π,
    sequentialCochainOriginalLimitIso_hom_π, originalCone, NatTrans.id_app,
    tripleTower, Functor.const_map_app, Category.id_comp, Category.comp_id]

/-- The original limiting-point map retains its nonzero unit image. -/
theorem originalLimitTriple_one_ne_zero :
    homologyMap originalLimitTriple 1 (originalClass 1) ≠ 0 := by
  rw [originalLimitTriple_eq]
  exact tripleComplex_one_ne_zero

/-- The original limiting-point map retains its nonzero killed class. -/
theorem originalLimitTriple_two : homologyMap originalLimitTriple 1 (originalClass 2) = 0 := by
  rw [originalLimitTriple_eq]
  exact tripleComplex_two

end SequentialCochainMilnorModSixTests
