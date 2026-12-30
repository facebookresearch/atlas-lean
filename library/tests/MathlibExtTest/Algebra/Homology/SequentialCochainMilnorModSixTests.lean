/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.SequentialCochainMilnorModels
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Mathlib.CategoryTheory.Functor.OfSequence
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
    let p : c.pt ⟶ K := c.π.app (op 0)
    let q : c.pt ⟶ K := c.π.app (op n)
    have hw : q ≫ 𝟙 K = p := c.w (homOfLE (Nat.zero_le n)).op
    have h : p ≫ 𝟙 K = q :=
      (Category.comp_id p).trans (hw.symm.trans (Category.comp_id q))
    exact h
  uniq c f hf := by
    let m : c.pt ⟶ K := f
    let p : c.pt ⟶ K := c.π.app (op 0)
    have h : m ≫ 𝟙 K = p := hf (op 0)
    exact (Category.comp_id m).symm.trans h

local instance : HasLimit T := HasLimit.mk ⟨originalCone, originalConeIsLimit⟩

/-- The original bonding maps have literal identity sections in every degree. -/
def degreeSection (n : ℕ) (i : ℤ) :
    (T.obj (op n)).X i ⟶ (T.obj (op (n + 1))).X i := 𝟙 _

/-- These are sections of the actual original cochain bonding maps. -/
theorem degreeSection_comp_bonding (n : ℕ) (i : ℤ) :
    degreeSection n i ≫ (T.map (homOfLE (Nat.le_succ n)).op).f i = 𝟙 _ := by
  let b : HomologicalComplex.Hom K K := 𝟙 K
  change 𝟙 (K.X i) ≫ b.f i = 𝟙 (K.X i)
  exact (Category.id_comp (b.f i)).trans (HomologicalComplex.id_f K i)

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
  epi_sequentialDifference_of_sections (sequentialCochainHomologyTower T i)
    (fun _ => 𝟙 _) (by
      intro n
      let H := homologyFunctor C (ComplexShape.up ℤ) i
      change 𝟙 (H.obj K) ≫ H.map (𝟙 K) = 𝟙 (H.obj K)
      exact (Category.id_comp (H.map (𝟙 K))).trans (H.map_id K))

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
  have h' := congrArg (fun y : ↥(K.homology 1) => originalHomologyIso.hom y) h
  have hz : originalHomologyIso.hom (0 : ↥(K.homology 1)) = (0 : ZMod 6) :=
    map_zero originalHomologyIso.hom.hom
  exact hx ((originalClass_read x).symm.trans (h'.trans hz))

/-- The original unit class is nonzero. -/
theorem originalClass_one_ne_zero : originalClass 1 ≠ 0 :=
  originalClass_ne_zero 1 (by decide)

/-- The original class two is also nonzero. -/
theorem originalClass_two_ne_zero : originalClass 2 ≠ 0 :=
  originalClass_ne_zero 2 (by decide)

/-- The original class three is also nonzero. -/
theorem originalClass_three_ne_zero : originalClass 3 ≠ 0 :=
  originalClass_ne_zero 3 (by decide)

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
  have eval {X Y : C} (e : X ⟶ Y) (f : Y ⟶ Y) (g : X ⟶ X)
      (h : e ≫ f = g ≫ e) (y : ↥X) : f.hom (e.hom y) = e.hom (g.hom y) :=
    congrArg (fun a : X ⟶ Y => a.hom y) h
  let H : C := K.homology 1
  let e : G ⟶ H := originalHomologyIso.inv
  let f : H ⟶ H := homologyMap tripleComplex 1
  have hn : e ≫ f = triple ≫ e :=
    HomologicalComplex.singleObjHomologySelfIso_inv_naturality (ComplexShape.up ℤ) 1 triple
  have h : f.hom (e.hom x) = e.hom (triple.hom x) := eval e f triple hn x
  have hx : triple.hom x = (3 : ℕ) • x := triple_apply x
  exact h.trans (congrArg (fun y : ZMod 6 => e.hom y) hx)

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
  have h : (3 : ℕ) • (2 : ZMod 6) = 0 := by decide
  exact (tripleComplex_class 2).trans
    ((congrArg originalClass h).trans (map_zero originalHomologyIso.inv.hom))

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
  let e : K ≅ limit T := sequentialCochainOriginalLimitIso T originalCone originalConeIsLimit
  let m := limMap tripleTower
  have hm : e.hom ≫ m = tripleComplex ≫ e.hom := by
    apply limit.hom_ext (F := T)
    rintro ⟨n⟩
    let p : limit T ⟶ K := limit.π T (op n)
    have he : e.hom ≫ p = 𝟙 K :=
      sequentialCochainOriginalLimitIso_hom_π T originalCone originalConeIsLimit n
    have hmp : m ≫ p = p ≫ tripleComplex := limMap_π tripleTower (op n)
    have hLeft : (e.hom ≫ m) ≫ p = tripleComplex :=
      (Category.assoc e.hom m p).trans
        ((congrArg (fun f => e.hom ≫ f) hmp).trans
          ((Category.assoc e.hom p tripleComplex).symm.trans
            ((congrArg (fun f => f ≫ tripleComplex) he).trans (Category.id_comp tripleComplex))))
    have hRight : (tripleComplex ≫ e.hom) ≫ p = tripleComplex :=
      (Category.assoc tripleComplex e.hom p).trans
        ((congrArg (fun f => tripleComplex ≫ f) he).trans (Category.comp_id tripleComplex))
    exact hLeft.trans hRight.symm
  exact (Category.assoc e.hom m e.inv).symm.trans
    ((congrArg (fun f => f ≫ e.inv) hm).trans
      ((Category.assoc tripleComplex e.hom e.inv).trans
        ((congrArg (fun f => tripleComplex ≫ f) e.hom_inv_id).trans (Category.comp_id tripleComplex))))

/-- The original limiting-point map retains its nonzero unit image. -/
theorem originalLimitTriple_one_ne_zero :
    homologyMap originalLimitTriple 1 (originalClass 1) ≠ 0 := by
  rw [originalLimitTriple_eq]
  exact tripleComplex_one_ne_zero

/-- The original limiting-point map retains its nonzero killed class. -/
theorem originalLimitTriple_two : homologyMap originalLimitTriple 1 (originalClass 2) = 0 := by
  rw [originalLimitTriple_eq]
  exact tripleComplex_two

namespace NonidentityBonding

private def multiply (a : ZMod 6) : G ⟶ G :=
  AddCommGrpCat.ofHom
    { toFun := fun x => a * x
      map_zero' := mul_zero a
      map_add' := mul_add a }

private abbrev tower : ℕᵒᵖ ⥤ C :=
  Functor.ofOpSequence (X := fun _ : ℕ => G) (fun _ => multiply 5)

private theorem tower_bond (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op = multiply 5 := by
  apply Functor.ofOpSequence_map_homOfLE_succ

/-- Multiplication by five is a nonidentity bond in the actual inverse sequence. -/
private theorem bond_ne_id (n : ℕ) : tower.map (homOfLE (Nat.le_succ n)).op ≠ 𝟙 G := by
  intro h
  have he := ConcreteCategory.congr_hom ((tower_bond n).symm.trans h) (1 : ZMod 6)
  change (5 : ZMod 6) * 1 = 1 at he
  exact (by decide : (5 : ZMod 6) * 1 ≠ 1) he

private def sections (n : ℕ) : tower.obj (op n) ⟶ tower.obj (op (n + 1)) := multiply 5

private theorem sections_comp_bond (n : ℕ) :
    sections n ≫ tower.map (homOfLE (Nat.le_succ n)).op = 𝟙 _ := by
  have h : multiply 5 ≫ multiply 5 = 𝟙 G := by
    apply AddCommGrpCat.ext
    intro x
    change (5 : ZMod 6) * (5 * x) = x
    rw [← mul_assoc, show (5 : ZMod 6) * 5 = 1 by decide, one_mul]
  exact (congrArg (fun g : G ⟶ G => multiply 5 ≫ g) (tower_bond n)).trans h

private def inputCoordinate : ℕ → ZMod 6
  | 0 => 1
  | 1 => 2
  | _ => 0

private def projection (n : ℕ) : sequentialProduct tower ⟶ G :=
  Pi.π (fun k : ℕ => tower.obj (op k)) n

private def inputMap : G ⟶ sequentialProduct tower :=
  Pi.lift (fun n : ℕ => (multiply (inputCoordinate n) : G ⟶ tower.obj (op n)))

private def input : ↥(sequentialProduct (C := C) tower) := inputMap (1 : ZMod 6)

private theorem input_projection (n : ℕ) : projection n input = inputCoordinate n := by
  have h : inputMap ≫ projection n = multiply (inputCoordinate n) :=
    Pi.lift_comp_π (fun k : ℕ => (multiply (inputCoordinate k) : G ⟶ tower.obj (op k))) n
  have he : projection n input = inputCoordinate n * 1 :=
    (AddCommGrpCat.comp_apply inputMap (projection n) (1 : ZMod 6)).symm.trans
      (ConcreteCategory.congr_hom h (1 : ZMod 6))
  exact he.trans (mul_one _)

private def solution : ↥(sequentialProduct (C := C) tower) :=
  sequentialDifferenceSection tower sections input

private def solutionCoordinate (n : ℕ) : ZMod 6 := projection n solution

private theorem solution_projection (n : ℕ) :
    solutionCoordinate n = sequentialDifferenceSectionCoordinate tower sections n input := by
  let e := sequentialDifferenceSection tower sections
  have h : e ≫ projection n = sequentialDifferenceSectionCoordinate tower sections n :=
    sequentialDifferenceSection_π tower sections n
  exact (AddCommGrpCat.comp_apply e (projection n) input).symm.trans
    (ConcreteCategory.congr_hom h input)

private theorem solution_zero : solutionCoordinate 0 = 0 := by
  have h : sequentialDifferenceSectionCoordinate tower sections 0 input = 0 :=
    ConcreteCategory.congr_hom (sequentialDifferenceSectionCoordinate_zero tower sections) input
  exact (solution_projection 0).trans h

private theorem solution_succ (n : ℕ) :
    solutionCoordinate (n + 1) = 5 * (solutionCoordinate n - inputCoordinate n) := by
  let p : sequentialProduct (C := C) tower ⟶ G := sequentialDifferenceSectionCoordinate tower sections n
  let s : G ⟶ G := sections n
  have hs : sequentialDifferenceSectionCoordinate tower sections (n + 1) = (p - projection n) ≫ s :=
    sequentialDifferenceSectionCoordinate_succ tower sections n
  have h : sequentialDifferenceSectionCoordinate tower sections (n + 1) input =
      5 * ((p input : ZMod 6) - (projection n input : ZMod 6)) :=
    (ConcreteCategory.congr_hom hs input).trans (AddCommGrpCat.comp_apply (p - projection n) s input)
  exact (solution_projection (n + 1)).trans (h.trans
    (congrArg (fun z : ZMod 6 => 5 * z)
      (congrArg₂ (fun x y : ZMod 6 => x - y) (solution_projection n).symm (input_projection n))))

/-- The public Roos section starts with the required coordinates on `(1, 2, 0, …)`. -/
private theorem solution_first_four :
    (solutionCoordinate 0, solutionCoordinate 1, solutionCoordinate 2, solutionCoordinate 3) =
      (0, 1, 1, 5) := by
  have h₁ : solutionCoordinate 1 = 1 := (solution_succ 0).trans (by rw [solution_zero]; decide)
  have h₂ : solutionCoordinate 2 = 1 := (solution_succ 1).trans (by rw [h₁]; decide)
  have h₃ : solutionCoordinate 3 = 5 := (solution_succ 2).trans (by rw [h₂]; decide)
  rw [solution_zero, h₁, h₂, h₃]

/-- The constructed section solves the literal product difference on the given input. -/
private theorem solution_difference : sequentialDifference tower solution = input :=
  ConcreteCategory.congr_hom (sequentialDifferenceSection_difference tower sections sections_comp_bond) input

/-- The actual section and bonding map satisfy `xₙ − 5xₙ₊₁ = yₙ` at every coordinate. -/
private theorem solution_coordinate_difference (n : ℕ) :
    solutionCoordinate n - 5 * solutionCoordinate (n + 1) = inputCoordinate n := by
  let b : G ⟶ G := tower.map (homOfLE (Nat.le_succ n)).op
  let p := projection n
  let q := projection (n + 1)
  let d := sequentialDifference tower
  have hp : d ≫ p = p - q ≫ b := sequentialDifference_π tower n
  have h : p (d solution) = solutionCoordinate n - b (solutionCoordinate (n + 1)) :=
    (AddCommGrpCat.comp_apply d p solution).symm.trans
      ((ConcreteCategory.congr_hom hp solution).trans
        (congrArg (fun z : ZMod 6 => p solution - z) (AddCommGrpCat.comp_apply q b solution)))
  have hb : b (solutionCoordinate (n + 1)) = 5 * solutionCoordinate (n + 1) :=
    ConcreteCategory.congr_hom (tower_bond n) (solutionCoordinate (n + 1))
  have hd := congrArg (fun z : ↥(sequentialProduct (C := C) tower) => p z) solution_difference
  exact (congrArg (fun z : ZMod 6 => solutionCoordinate n - z) hb.symm).trans
    (h.symm.trans (hd.trans (input_projection n)))

end NonidentityBonding

end SequentialCochainMilnorModSixTests
