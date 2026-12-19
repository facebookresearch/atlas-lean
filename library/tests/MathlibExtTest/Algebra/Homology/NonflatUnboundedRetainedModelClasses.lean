/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedRetainedIntegerHomologyReaders
public import MathlibExtTest.Algebra.Homology.NativeTensorModTwoConeControls
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Nonflat coefficients on the actual unbounded retained model

The actual integer tensor coefficient from the published native cone controls
is nonflat and does not preserve monomorphisms. Nevertheless it maps the supplied
unbounded retained-model HomotopyEquiv to a native equivalence. Its image model
has zero differential, so native `ofZeros` data give concrete class readers.

The original tensor unit is inserted into either retained integer coordinate.
Projection reads that same nonzero unit, proving nonzero image homology in every
integer degree. None of these model conclusions is an exactness or original-
homology preservation assumption on the coefficient functor.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The original scalar module is the native integer module on the integer ring.
Its published tensor unit supplies the two nonzero retained-coordinate classes. -/
abbrev scalarModule : V := ModuleCat.of ℤ ℤ
/-- The coefficient is the actual published right tensor by the cyclic order-two
integer module. Its failure of flatness and monomorphism preservation is retained. -/
abbrev F : V ⥤ V := MathlibExtTest.NativeIntegerCone.tensorTwo

/-- The first original retained integer coordinate is a concrete embedding
of the scalar module, with the second coordinate zero. Its section identity
will retain the actual published nonzero tensor unit after coefficients. -/
def firstEmbedding : scalarModule ⟶ retainedModule := ModuleCat.ofHom
  { toFun := fun x => (x, 0)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The second original retained integer coordinate is the corresponding
concrete embedding. The two embeddings supply distinct tensor-coordinate
classes in the original retained model in every unbounded degree. -/
def secondEmbedding : scalarModule ⟶ retainedModule := ModuleCat.ofHom
  { toFun := fun x => (0, x)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; simp }

/-- The actual first-coordinate integer projection is the original left
inverse of the first embedding. It is also the coordinate test distinguishing
the two coefficient classes, without a faithful coefficient hypothesis. -/
def firstProjection : retainedModule ⟶ scalarModule := ModuleCat.ofHom
  { toFun := fun x => x.1
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

/-- The original second-coordinate projection supplies the corresponding
class readout on the second embedding. Both coordinate maps are integer-linear
and retain the same original scalar module under the tensor coefficient. -/
def secondProjection : retainedModule ⟶ scalarModule := ModuleCat.ofHom
  { toFun := fun x => x.2
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

/-- Both original coordinate embeddings have their actual projection as a
left inverse. These are direct coordinate identities, so their coefficient
images remain sections even though the tensor coefficient is nonflat. -/
theorem coordinate_sections :
    firstEmbedding ≫ firstProjection = 𝟙 scalarModule ∧
      secondEmbedding ≫ secondProjection = 𝟙 scalarModule := by
  constructor <;> ext x <;> rfl

/-- The first projection annihilates the second original coordinate embedding.
This actual zero composite is preserved by the additive tensor coefficient
and gives a coordinate distinction between the two nonzero retained classes. -/
theorem second_first_zero : secondEmbedding ≫ firstProjection = 0 := by
  ext x <;> rfl

private theorem mapped_retained_f_zero (i : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i).f = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

private theorem mapped_retained_g_zero (i : ℤ) :
    (((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i).g = 0 := by
  simp [retainedComplex, HomologicalComplex.sc, CochainComplex.of.d]

/-- Native zero-differential data read the actual tensor-image retained-model
homology into the coefficient image of the original two-coordinate module.
No claim that the tensor functor preserves original homology is used. -/
def tensorRetainedReadout (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).homology i ⟶ F.obj retainedModule :=
  (ShortComplex.HomologyData.ofZeros
    (((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (by exact mapped_retained_f_zero i) (by exact mapped_retained_g_zero i)).left.homologyIso.hom

/-- The inverse of those actual native zero-differential data gives tensor-
retained classes. Its source is the original retained module's coefficient
image, without a projective image or an expected homology Iso premise. -/
def tensorRetainedUnit (i : ℤ) : F.obj retainedModule ⟶
    ((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).homology i :=
  (ShortComplex.HomologyData.ofZeros
    (((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (by exact mapped_retained_f_zero i) (by exact mapped_retained_g_zero i)).left.homologyIso.inv

/-- The tensor-retained unit/readout characteristic is the original module
identity. This native inverse/hom law is an actual class readout for the
nonflat coefficient, not a preservation-of-original-homology assumption. -/
@[reassoc]
theorem tensorRetainedUnit_readout (i : ℤ) :
    tensorRetainedUnit i ≫ tensorRetainedReadout i = 𝟙 (F.obj retainedModule) := by
  exact (ShortComplex.HomologyData.ofZeros
    (((F.mapHomologicalComplex (.up ℤ)).obj retainedComplex).sc i)
    (mapped_retained_f_zero i) (mapped_retained_g_zero i)).left.homologyIso.inv_hom_id

/-- The concrete actual-model equivalence reads full tensor-image homology
into the original retained coefficient module. It uses the native mapped
HomotopyEquiv, so additivity suffices despite genuine failure of flatness. -/
def tensorFullReadout (i : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i ⟶ F.obj retainedModule :=
  ((F.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).hom ≫ tensorRetainedReadout i

/-- The original retained coefficient module supplies actual full-image
classes through the inverse native mapped model equivalence. These classes
exist in every integer degree of the original unbounded complex. -/
def tensorFullUnit (i : ℤ) : F.obj retainedModule ⟶
    ((F.mapHomologicalComplex (.up ℤ)).obj fullComplex).homology i :=
  tensorRetainedUnit i ≫ ((F.mapHomotopyEquiv actualRetainedModel).toHomologyIso i).inv

/-- The full tensor-image class characteristic is the original retained
coefficient identity, because the actual mapped model Iso cancels in the native
inverse/hom order. No coefficient exactness or original-Hn comparison is assumed. -/
@[reassoc]
theorem tensorFullUnit_readout (i : ℤ) :
    tensorFullUnit i ≫ tensorFullReadout i = 𝟙 (F.obj retainedModule) := by
  simp only [tensorFullUnit, tensorFullReadout, Category.assoc,
    Iso.inv_hom_id_assoc, tensorRetainedUnit_readout]

/-- The first tensor coordinate is the image of the original integer first
embedding applied to the published nonzero tensor unit. It is an actual
element of the retained coefficient module, without a nonzero-element premise. -/
def firstTensorCoordinate : F.obj retainedModule :=
  F.map firstEmbedding MathlibExtTest.NativeIntegerCone.tensorTwo_unit

/-- The second tensor coordinate is defined from the original second integer
embedding and the same actual tensor unit. The two coordinate projections,
rather than a proposed field/vector-space model, distinguish these classes. -/
def secondTensorCoordinate : F.obj retainedModule :=
  F.map secondEmbedding MathlibExtTest.NativeIntegerCone.tensorTwo_unit

/-- The first retained coefficient coordinate is nonzero because its actual
first projection reads the published nonzero tensor unit. The argument uses
only the original section identity preserved by the additive coefficient. -/
theorem firstTensorCoordinate_ne_zero : firstTensorCoordinate ≠ 0 := by
  intro h
  have hs : F.map firstEmbedding ≫ F.map firstProjection = 𝟙 (F.obj scalarModule) := by
    rw [← F.map_comp, coordinate_sections.1, F.map_id]
  have hv := ConcreteCategory.congr_hom hs MathlibExtTest.NativeIntegerCone.tensorTwo_unit
  change F.map firstProjection firstTensorCoordinate = MathlibExtTest.NativeIntegerCone.tensorTwo_unit at hv
  rw [h, map_zero] at hv
  exact MathlibExtTest.NativeIntegerCone.tensorTwo_unit_ne_zero hv.symm

/-- The actual first tensor coordinate gives a nonzero class in full-image
homology in every integer degree. Reading that class returns the original
nonzero tensor coordinate, even though the coefficient fails to preserve monos. -/
theorem tensorFullUnit_first_ne_zero (i : ℤ) : tensorFullUnit i firstTensorCoordinate ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom (tensorFullUnit_readout i) firstTensorCoordinate
  change tensorFullReadout i (tensorFullUnit i firstTensorCoordinate) = firstTensorCoordinate at hv
  rw [h, map_zero] at hv
  exact firstTensorCoordinate_ne_zero hv.symm

/-- The coefficient is genuinely nonflat over the original integer ring.
This reuses the exact published native tensor obstruction, which is independent
of the actual homotopy-model and class-readout constructions above. -/
theorem actual_coefficient_nonflat : ¬ Module.Flat ℤ (ZMod 2) :=
  MathlibExtTest.NativeIntegerCone.tensorTwo_module_not_flat

/-- The actual coefficient also fails to preserve monomorphisms. Thus the
unbounded nonzero model-class transport is not justified by an implicit exact
or Flat coefficient shortcut; only the native mapped homotopy equivalence is used. -/
theorem actual_coefficient_not_preservesMonos : ¬ F.PreservesMonomorphisms :=
  MathlibExtTest.NativeIntegerCone.tensorTwo_not_preservesMonomorphisms

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
