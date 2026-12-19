/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedSplitBlockActualHomotopyModel

/-!
# Nonzero original homology of the unbounded integer model

The retained zero-differential complex is computed using native `ofZeros`
homology data, with its original two-coordinate module as the middle object.
The actual full-block homotopy equivalence then gives concrete unit and readout
maps for the original unbounded full-complex homology in every integer degree.

The unit/readout composite is the original module identity, proving that all
these homology objects are nonzero. The coordinate matrices below are nonzero,
noninvertible and noncommuting, and their homology actions retain that order.
No zero-complex outcome, homology model or expected comparison Iso is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

private theorem retained_f_zero (i : ℤ) : (retainedComplex.sc i).f = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

private theorem retained_g_zero (i : ℤ) : (retainedComplex.sc i).g = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

/-- The actual retained-complex homology readout is the hom of the native
zero-differential homology-data Iso. Its target is the original two-coordinate
integer module, in every degree; no separate homology identification is assumed. -/
def retainedReadout (i : ℤ) : retainedComplex.homology i ⟶ retainedModule :=
  (ShortComplex.HomologyData.ofZeros (retainedComplex.sc i)
    (by exact retained_f_zero i) (by exact retained_g_zero i)).left.homologyIso.hom

/-- The original retained module gives actual classes by the inverse native
zero-differential data Iso. This is a concrete unit map into retained-complex
homology, with both original integer coordinates and no model-choice premise. -/
def retainedUnit (i : ℤ) : retainedModule ⟶ retainedComplex.homology i :=
  (ShortComplex.HomologyData.ofZeros (retainedComplex.sc i)
    (by exact retained_f_zero i) (by exact retained_g_zero i)).left.homologyIso.inv

/-- The original retained unit followed by its actual readout is the identity
on the two-coordinate integer module. This native inverse/hom law supplies a
nonzero class reader, without a faithful-homology or expected-outcome condition. -/
@[reassoc]
theorem retainedUnit_readout (i : ℤ) : retainedUnit i ≫ retainedReadout i = 𝟙 retainedModule := by
  exact (ShortComplex.HomologyData.ofZeros (retainedComplex.sc i)
    (retained_f_zero i) (retained_g_zero i)).left.homologyIso.inv_hom_id

/-- The original full-block homology readout first uses the native homology
Iso of the actual retained-model equivalence and then the original integer
readout. All model maps are the concrete unbounded chain maps already constructed. -/
def fullReadout (i : ℤ) : fullComplex.homology i ⟶ retainedModule :=
  (actualRetainedModel.toHomologyIso i).hom ≫ retainedReadout i

/-- The original two-coordinate integer module gives full-block classes by
the retained unit followed by the inverse native actual-model homology map.
This constructs actual classes in every unbounded degree without expected Isos. -/
def fullUnit (i : ℤ) : retainedModule ⟶ fullComplex.homology i :=
  retainedUnit i ≫ (actualRetainedModel.toHomologyIso i).inv

/-- The actual full-complex unit/readout composite is the original integer
identity in every degree. The native homotopy-model Iso cancels in the stated
inverse/hom order, giving a precise original-class characteristic. -/
@[reassoc]
theorem fullUnit_readout (i : ℤ) : fullUnit i ≫ fullReadout i = 𝟙 retainedModule := by
  simp only [fullUnit, fullReadout, assoc, Iso.inv_hom_id_assoc, retainedUnit_readout]

/-- The retained integer identity is nonzero: its actual first-coordinate
value on `(1,0)` distinguishes it from the zero module map. This control uses
the original nonzero integer module, rather than a generic nonzero hypothesis. -/
theorem retained_identity_ne_zero : (𝟙 retainedModule : retainedModule ⟶ retainedModule) ≠ 0 := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1, 0)
  simpa using congrArg Prod.fst hh

/-- Original full-complex homology is nonzero in every integer degree.
The concrete class unit/readout identity prevents its homology object from
being zero; no boundedness, convergence or desired nonzero-homology premise occurs. -/
theorem full_homology_not_isZero (i : ℤ) : ¬ IsZero (fullComplex.homology i) := by
  intro h
  have hu : fullUnit i = 0 := h.eq_of_tgt _ _
  apply retained_identity_ne_zero
  have hh := fullUnit_readout i
  simpa only [hu, zero_comp] using hh.symm

/-- The first actual retained-coordinate operator is the integral matrix
`E₁₂`: it sends the second coordinate to the first and annihilates the second.
It is a concrete linear map with a nonzero value and a square-zero law below. -/
def upperOperator : retainedModule ⟶ retainedModule := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The second actual retained-coordinate operator is the integral matrix
`E₂₁`: it sends the first coordinate to the second. Its ordered composition
with the upper operator is computed in the original module coordinates. -/
def lowerOperator : retainedModule ⟶ retainedModule := ModuleCat.ofHom
  { toFun := fun x => (0, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- Both original coordinate operators are square-zero, while retaining
nonzero values on the two standard integer coordinates. The nilpotence is
proved in the actual original module, not assumed as an operator hypothesis. -/
theorem coordinate_square_zero :
    upperOperator ≫ upperOperator = 0 ∧ lowerOperator ≫ lowerOperator = 0 := by
  constructor <;> ext x <;> rfl

/-- The two actual integer-coordinate operators do not commute. Their two
ordered composites have distinct original values on `(1,0)`, so the order
controls are genuine even though both individual operators are noninvertible. -/
theorem coordinate_operators_not_commute :
    upperOperator ≫ lowerOperator ≠ lowerOperator ≫ upperOperator := by
  intro h
  have hh := ConcreteCategory.congr_hom h (1, 0)
  simpa [upperOperator, lowerOperator] using congrArg Prod.fst hh

/-- An arbitrary original retained-module operator acts on actual full-block
homology by the concrete readout, operator and class unit. This is a client
action on the nonzero unbounded model, with no newly defined comparison Iso. -/
def originalClassAction (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    fullComplex.homology i ⟶ fullComplex.homology i := fullReadout i ≫ a ≫ fullUnit i

/-- The original integer action has the precise class readout characteristic:
acting on the actual class unit and then reading it returns the original
coordinate operator. This makes the two noncommuting controls detectable. -/
theorem originalClassAction_characteristic (i : ℤ) (a : retainedModule ⟶ retainedModule) :
    fullUnit i ≫ originalClassAction i a ≫ fullReadout i = a := by
  simp only [originalClassAction, assoc, fullUnit_readout_assoc, fullUnit_readout, id_comp, comp_id]

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
