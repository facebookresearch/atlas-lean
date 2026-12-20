/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CokernelComp
public import MathlibExt.Algebra.Homology.ShortComplex.FunctorIso
public import MathlibExt.Algebra.Homology.ShortComplex.FunctorIsoHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Cokernel inference and nonidentity diagram-comparison values

The generic checks use the exported cokernel abbreviation and typeclass
inference, without invoking an instance proof by name. The finite client
uses the identity coefficient functor and a constant diagram of degree-zero
cochains over ZMod11. The three term isomorphisms act by 2,3,5; their inverses
act by 6,4,9. The homology comparisons are checked against these actual
term maps using the canonical coefficient homology chart. Their values on
the unit distinguish all projections and both orientations.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FunctorIsoZModElevenComparisons

open CategoryTheory CategoryTheory.Limits HomologicalComplex

section GenericCokernelInference

variable {C : Type*} [Category C] [Abelian C] {X Y Z : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The exported abbreviation infers its epic second map without further hypotheses. -/
example : Epi (ShortComplex.cokernelCompSequence f g).g := inferInstance

/-- Only monicity of the second original map is needed for the first map. -/
example [Mono g] : Mono (ShortComplex.cokernelCompSequence f g).f := inferInstance

end GenericCokernelInference

/-- The fixed finite coefficient ring distinguishes all six expected values. -/
abbrev R := ZMod 11

/-- The finite client uses the integer-indexed cochain category of R-modules. -/
abbrev C := ModuleCat.{0} R

/-- The three terms use the regular R-module. -/
abbrev M : C := ModuleCat.of R R

/-- Its cochain complex is the native single complex in degree zero. -/
abbrev K : CochainComplex C ℤ := (single C (.up ℤ) 0).obj M

/-- The diagram index is a nonempty discrete singleton. -/
abbrev J := Discrete PUnit

/-- The distinguished diagram object is its only point. -/
def point : J := Discrete.mk PUnit.unit

/-- The original scalar operator is the R-linear scalar map on the chosen module. -/
def scalarHom (a : R) (N : C) : N ⟶ N := ModuleCat.ofHom (a • LinearMap.id)

/-- The scalar operator retains its actual value on every module vector. -/
theorem scalarHom_apply (a : R) (N : C) (x : N) : scalarHom a N x = a • x := rfl

/-- Two concrete inverse scalars give their actual module isomorphism. -/
def scalarIso (a b : R) (hab : a * b = 1) (hba : b * a = 1) (N : C) : N ≅ N where
  hom := scalarHom a N
  inv := scalarHom b N
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change b • (a • x) = x
    rw [smul_smul, hba, one_smul]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change a • (b • x) = x
    rw [smul_smul, hab, one_smul]

/-- Scalar two is a genuine natural coefficient isomorphism with inverse six. -/
def coefficientTwoIso : (𝟭 C) ≅ (𝟭 C) :=
  NatIso.ofComponents (fun N => scalarIso 2 6 (by decide) (by decide) N) (by
    intro N P f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : R) • f x = f ((2 : R) • x)
    exact (f.hom.map_smul (2 : R) x).symm)

/-- The regular module row has zero arrows between its three terms. -/
def moduleRow : ShortComplex C := ShortComplex.mk (0 : M ⟶ M) 0 (by simp)

/-- The public functor-isomorphism API acts on this concrete module row. -/
def moduleComparison : (moduleRow.map (𝟭 C)) ≅ (moduleRow.map (𝟭 C)) :=
  (Functor.mapShortComplexNatIso coefficientTwoIso).app moduleRow

/-- The first functor-comparison projection sends the actual unit to two. -/
theorem moduleComparison_first : moduleComparison.hom.τ₁ (1 : R) = 2 := by
  change (2 : R) • (1 : R) = 2
  norm_num

/-- The middle functor-comparison projection retains the same coefficient operator. -/
theorem moduleComparison_middle : moduleComparison.hom.τ₂ (1 : R) = 2 := by
  change (2 : R) • (1 : R) = 2
  norm_num

/-- The final functor-comparison projection retains the same coefficient operator. -/
theorem moduleComparison_last : moduleComparison.hom.τ₃ (1 : R) = 2 := by
  change (2 : R) • (1 : R) = 2
  norm_num

/-- The inverse coefficient comparison sends the actual unit to six. -/
theorem moduleComparison_inverse : moduleComparison.inv.τ₂ (1 : R) = 6 := by
  change (6 : R) • (1 : R) = 6
  norm_num

/-- The public composition comparison is evaluated on the same concrete row. -/
def moduleCompositionComparison :
    ((𝟭 C).mapShortComplex ⋙ (𝟭 C).mapShortComplex).obj moduleRow ≅
      ((𝟭 C) ⋙ (𝟭 C)).mapShortComplex.obj moduleRow :=
  (Functor.mapShortComplexCompIso (𝟭 C) (𝟭 C)).app moduleRow

/-- The composition comparison retains the actual middle unit. -/
theorem moduleCompositionComparison_unit :
    moduleCompositionComparison.hom.τ₂ (1 : R) = 1 := rfl

/-- The first term's chain isomorphism is multiplication by two, with inverse six. -/
def termTwoIso : K ≅ K :=
  (single C (.up ℤ) 0).mapIso (scalarIso 2 6 (by decide) (by decide) M)

/-- The middle term's chain isomorphism is multiplication by three, with inverse four. -/
def termThreeIso : K ≅ K :=
  (single C (.up ℤ) 0).mapIso (scalarIso 3 4 (by decide) (by decide) M)

/-- The final term's chain isomorphism is multiplication by five, with inverse nine. -/
def termFiveIso : K ≅ K :=
  (single C (.up ℤ) 0).mapIso (scalarIso 5 9 (by decide) (by decide) M)

/-- The original short complex has independent degree-zero cochain terms and zero arrows. -/
def row : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk (0 : K ⟶ K) 0 (by simp)

/-- The actual three different scalar isomorphisms form a nonidentity row isomorphism. -/
def rowIso : row ≅ row :=
  ShortComplex.isoMk termTwoIso termThreeIso termFiveIso (by simp [row]) (by simp [row])

/-- The diagram is the native constant diagram of this short complex. -/
def diagram : J ⥤ ShortComplex (CochainComplex C ℤ) := (Functor.const J).obj row

/-- The given comparison uses the three actual row components after identity coefficients. -/
def diagramIso : diagram ⋙ ((𝟭 C).mapHomologicalComplex (.up ℤ)).mapShortComplex ≅ diagram :=
  NatIso.ofComponents (fun _ => rowIso) (by intro j k f; simp [diagram])

/-- The source degree-zero homology has its native regular-module chart. -/
def homologyChart : K.homology 0 ≅ M := singleObjHomologySelfIso (.up ℤ) 0 M

/-- The original unit class is represented by one in the native single homology chart. -/
def unitClass : K.homology 0 := homologyChart.inv (1 : R)

/-- Identity coefficients use the existing canonical native homology comparison. -/
def coefficientHomologyChart :
    (((𝟭 C).mapHomologicalComplex (.up ℤ)).obj K).homology 0 ≅ (𝟭 C).obj (K.homology 0) :=
  (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) (0 : ℤ) (𝟭 C)).app K

/-- The unit in the coefficient source is the canonical image of the original unit class. -/
def coefficientUnit : (𝟭 C).obj (K.homology 0) := coefficientHomologyChart.hom unitClass

/-- The first public diagram-homology comparison uses its actual first row component. -/
def firstComparison :
    (diagram ⋙ ShortComplex.π₁ ⋙ homologyFunctor C (.up ℤ) 0 ⋙ (𝟭 C)) ≅
      (diagram ⋙ ShortComplex.π₁ ⋙ homologyFunctor C (.up ℤ) 0) :=
  Functor.mapShortComplexHomologyNatIso₁ diagram diagram (𝟭 C) diagramIso (0 : ℤ)

/-- The middle public diagram-homology comparison uses its actual second row component. -/
def middleComparison :
    (diagram ⋙ ShortComplex.π₂ ⋙ homologyFunctor C (.up ℤ) 0 ⋙ (𝟭 C)) ≅
      (diagram ⋙ ShortComplex.π₂ ⋙ homologyFunctor C (.up ℤ) 0) :=
  Functor.mapShortComplexHomologyNatIso₂ diagram diagram (𝟭 C) diagramIso (0 : ℤ)

/-- The final public diagram-homology comparison uses its actual third row component. -/
def lastComparison :
    (diagram ⋙ ShortComplex.π₃ ⋙ homologyFunctor C (.up ℤ) 0 ⋙ (𝟭 C)) ≅
      (diagram ⋙ ShortComplex.π₃ ⋙ homologyFunctor C (.up ℤ) 0) :=
  Functor.mapShortComplexHomologyNatIso₃ diagram diagram (𝟭 C) diagramIso (0 : ℤ)

/-- The first comparison's canonical source chart gives the genuine first homology map. -/
theorem firstComparison_term :
    coefficientHomologyChart.hom ≫ firstComparison.hom.app point = homologyMap termTwoIso.hom 0
      := by
  change coefficientHomologyChart.hom ≫
    (coefficientHomologyChart.inv ≫ homologyMap termTwoIso.hom 0) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The middle comparison's canonical source chart gives the genuine middle homology map. -/
theorem middleComparison_term :
    coefficientHomologyChart.hom ≫ middleComparison.hom.app point = homologyMap
      termThreeIso.hom 0 := by
  change coefficientHomologyChart.hom ≫
    (coefficientHomologyChart.inv ≫ homologyMap termThreeIso.hom 0) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The final comparison's canonical source chart gives the genuine final homology map. -/
theorem lastComparison_term :
    coefficientHomologyChart.hom ≫ lastComparison.hom.app point = homologyMap termFiveIso.hom 0
      := by
  change coefficientHomologyChart.hom ≫
    (coefficientHomologyChart.inv ≫ homologyMap termFiveIso.hom 0) = _
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The first actual comparison reads the original unit as two. -/
theorem firstComparison_unit : homologyChart.hom (firstComparison.hom.app point
  coefficientUnit) = 2 := by
  change (coefficientHomologyChart.hom ≫ firstComparison.hom.app point ≫ homologyChart.hom)
    unitClass = 2
  rw [← Category.assoc, firstComparison_term]
  simp only [termTwoIso, Functor.mapIso_hom, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The middle actual comparison reads the original unit as three. -/
theorem middleComparison_unit : homologyChart.hom (middleComparison.hom.app point
  coefficientUnit) = 3 := by
  change (coefficientHomologyChart.hom ≫ middleComparison.hom.app point ≫ homologyChart.hom)
    unitClass = 3
  rw [← Category.assoc, middleComparison_term]
  simp only [termThreeIso, Functor.mapIso_hom, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The final actual comparison reads the original unit as five. -/
theorem lastComparison_unit : homologyChart.hom (lastComparison.hom.app point coefficientUnit)
  = 5 := by
  change (coefficientHomologyChart.hom ≫ lastComparison.hom.app point ≫ homologyChart.hom)
    unitClass = 5
  rw [← Category.assoc, lastComparison_term]
  simp only [termFiveIso, Functor.mapIso_hom, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The first inverse comparison has the actual inverse first homology map. -/
theorem firstComparison_inverse_term :
    firstComparison.inv.app point ≫ coefficientHomologyChart.inv = homologyMap termTwoIso.inv 0
      := by
  change (homologyMap termTwoIso.inv 0 ≫ coefficientHomologyChart.hom) ≫
    coefficientHomologyChart.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The middle inverse comparison has the actual inverse middle homology map. -/
theorem middleComparison_inverse_term :
    middleComparison.inv.app point ≫ coefficientHomologyChart.inv = homologyMap
      termThreeIso.inv 0 := by
  change (homologyMap termThreeIso.inv 0 ≫ coefficientHomologyChart.hom) ≫
    coefficientHomologyChart.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The final inverse comparison has the actual inverse final homology map. -/
theorem lastComparison_inverse_term :
    lastComparison.inv.app point ≫ coefficientHomologyChart.inv = homologyMap termFiveIso.inv 0
      := by
  change (homologyMap termFiveIso.inv 0 ≫ coefficientHomologyChart.hom) ≫
    coefficientHomologyChart.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse first comparison reads the actual inverse scalar six. -/
theorem firstComparison_inverse_unit :
    homologyChart.hom (coefficientHomologyChart.inv (firstComparison.inv.app point unitClass))
      = 6 := by
  change (firstComparison.inv.app point ≫ coefficientHomologyChart.inv ≫ homologyChart.hom)
    unitClass = 6
  rw [← Category.assoc, firstComparison_inverse_term]
  simp only [termTwoIso, Functor.mapIso_inv, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The inverse middle comparison reads the actual inverse scalar four. -/
theorem middleComparison_inverse_unit :
    homologyChart.hom (coefficientHomologyChart.inv (middleComparison.inv.app point unitClass))
      = 4 := by
  change (middleComparison.inv.app point ≫ coefficientHomologyChart.inv ≫ homologyChart.hom)
    unitClass = 4
  rw [← Category.assoc, middleComparison_inverse_term]
  simp only [termThreeIso, Functor.mapIso_inv, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The inverse final comparison reads the actual inverse scalar nine. -/
theorem lastComparison_inverse_unit :
    homologyChart.hom (coefficientHomologyChart.inv (lastComparison.inv.app point unitClass)) =
      9 := by
  change (lastComparison.inv.app point ≫ coefficientHomologyChart.inv ≫ homologyChart.hom)
    unitClass = 9
  rw [← Category.assoc, lastComparison_inverse_term]
  simp only [termFiveIso, Functor.mapIso_inv, singleObjHomologySelfIso_hom_naturality]
  norm_num [unitClass, homologyChart, scalarIso, scalarHom]

/-- The three forward component values are genuinely different. -/
theorem forward_scalars_distinguished : (2 : R) ≠ 3 ∧ (3 : R) ≠ 5 ∧ (2 : R) ≠ 5 := by decide

/-- The three inverse component values differ from their forward scalars. -/
theorem inverse_orientation_distinguished : (6 : R) ≠ 2 ∧ (4 : R) ≠ 3 ∧ (9 : R) ≠ 5 := by decide

end MathlibExtTest.FunctorIsoZModElevenComparisons
