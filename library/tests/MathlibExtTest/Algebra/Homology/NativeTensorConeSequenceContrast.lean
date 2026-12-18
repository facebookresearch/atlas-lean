/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSixTermSourceMaps
public import MathlibExtTest.Algebra.Homology.NativeTensorModTwoConeControls
public meta import Lean.Elab.Tactic.Omega

/-!
# An actual nonflat tensor kills a nonzero integer cone-sequence morphism

The original multiplication-by-four single comparison gives an exact native
cone six-term sequence. The strict source square of scalar two has a genuine
nonzero cone-homology component, from the published original cyclic class.

Under the actual native mod-two tensor, both endpoint maps and the actual
cone map vanish, so its native six-term source-sequence morphism is zero.
The two native cone sequences are separately exact. No preservation of
original homology or exactness by this nonflat coefficient is asserted.

Source: original integer cone controls, native tensor maps and source-sequence API.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.NativeConeSequence
open MathlibExtTest.NativeIntegerCone

namespace MathlibExtTest.NativeTensorConeSequence

/-- **The original multiplication-by-four cone has its literal native six-term sequence.**

In `V = ModuleCat.{0} ℤ`, use the actual native single comparison `comparison 4`.
Starting at degree zero, take its homology map, native cone inclusion,
negative connecting shift-map, and next-degree homology/inclusion. The
objects are the original cochain homology objects, without a chosen quotient model.

Source: native cochain homology and literal `ComposableArrows.mk₅`. -/
abbrev originalFourSequence : ComposableArrows V 5 :=
  ComposableArrows.mk₅ (homologyMap (comparison 4) 0)
    (homologyMap (mappingCone.inr (comparison 4)) 0)
    ((HomologicalComplex.homologyFunctor V (.up ℤ) 0).shiftMap
      ((mappingCone.triangle (comparison 4)).mor₃) 0 1 (by omega))
    (homologyMap (comparison 4) 1) (homologyMap (mappingCone.inr (comparison 4)) 1)

/-- **The actual original scalar-two endpoints form a strict source square.**

The native single map of twice identity commutes with the original single
map of multiplication by four. The square is derived from native additivity
and scalar identity composition, with no assumed comparison or homology law.

Source: the original single functor and native preadditive scalar laws. -/
theorem originalScalarSquare :
    comparison 4 ≫ S.map ((2 : ℤ) • 𝟙 Z) =
      S.map ((2 : ℤ) • 𝟙 Z) ≫ comparison 4 := by
  simp only [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

/-- **The original scalar square gives an actual endomorphism of the native four-cone sequence.**

Use the original two endpoint maps `S.map (2 • 𝟙 Z)` and their proved strict
square. The resulting sequence morphism has native homology of those maps
and of the original scalar cone map, in both integer degrees zero and one.
No invertibility or desired sequence-map value is an input.

Source: actual native cone source-sequence map. -/
def originalScalarSequenceMap : originalFourSequence ⟶ originalFourSequence :=
  nativeConeSixTermSourceMap (comparison 4) (comparison 4)
    (S.map ((2 : ℤ) • 𝟙 Z)) (S.map ((2 : ℤ) • 𝟙 Z)) originalScalarSquare 0

/-- **The actual cone component is the original scalar-two four-cone homology map.**

The cone slot of `originalScalarSequenceMap` is precisely
`H.map (scalarConeMap 4 2)`, retaining the original endpoint square and its
native cone-map definition. No scalar reader is assumed.

Source: original native cone map and sequence component definitions. -/
theorem originalScalarSequenceMap_cone :
    originalScalarSequenceMap.app (2 : Fin 6) = H.map (scalarConeMap 4 2) := rfl

/-- **The actual original source-sequence cone component is nonzero.**

The published original cyclic-four observation detects nonzero
`H.map (scalarConeMap 4 2)`. The actual source-sequence component has that
same original map, rather than a prescribed nonzero homology outcome.

Source: original scalar homology nonvanishing and actual component readout. -/
theorem originalScalarSequenceMap_cone_ne_zero :
    originalScalarSequenceMap.app (2 : Fin 6) ≠ 0 := by
  rw [originalScalarSequenceMap_cone]
  exact scalar_four_homology_ne_zero

/-- **The actual mod-two tensor has its native cochain-complex functor.**

Use the published original `tensorTwo : V ⥤ V`, with a genuine nonzero
tensor unit and failed original monomorphism preservation. Its additive
native complex functor is used as constructed; no exactness or original
homology-preservation assumption is introduced.

Source: native mapped-cochain functor of the actual tensor coefficient. -/
abbrev tensorComplex : CochainComplex V ℤ ⥤ CochainComplex V ℤ :=
  tensorTwo.mapHomologicalComplex (.up ℤ)

/-- **The actual tensor image of the original four comparison has its own native cone sequence.**

Take the native cone of `tensorComplex.map (comparison 4)`. Its five arrows
are the actual homology/inclusion/negative connecting/next-degree maps,
starting at degree zero. This sequence is kept distinct from tensor applied
to the original sequence's homology objects.

Source: native cochain cone of the actual mapped comparison. -/
abbrev tensorFourSequence : ComposableArrows V 5 :=
  ComposableArrows.mk₅ (homologyMap (tensorComplex.map (comparison 4)) 0)
    (homologyMap (mappingCone.inr (tensorComplex.map (comparison 4))) 0)
    ((HomologicalComplex.homologyFunctor V (.up ℤ) 0).shiftMap
      ((mappingCone.triangle (tensorComplex.map (comparison 4))).mor₃) 0 1 (by omega))
    (homologyMap (tensorComplex.map (comparison 4)) 1)
    (homologyMap (mappingCone.inr (tensorComplex.map (comparison 4))) 1)

/-- **The mapped original scalar square gives the actual tensor-cone source-sequence map.**

Map both original scalar-two endpoints and their actual source square by
`tensorComplex`, then use the native source-sequence map. Its cone component
uses the native cone map of the mapped endpoints, without an expected
functor-comparison square or homology identification.

Source: actual functor image of the original strict square and native source map. -/
def tensorScalarSequenceMap : tensorFourSequence ⟶ tensorFourSequence :=
  nativeConeSixTermSourceMap (tensorComplex.map (comparison 4))
    (tensorComplex.map (comparison 4))
    (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
    (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
    (by rw [← tensorComplex.map_comp, originalScalarSquare, tensorComplex.map_comp]) 0

/-- **The actual tensor coefficient kills the original scalar-two single endpoint.**

Native additivity identifies `S.map (2 • 𝟙 Z)` with the actual scalar identity
on the original single complex. The actual tensor target has two-torsion,
so its native cochain map is zero. No termwise projectivity or exactness is assumed.

Source: native single additivity and published tensor-two scalar cochain law. -/
theorem tensorScalarEndpoint_zero : tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)) = 0 := by
  rw [Functor.map_zsmul, Functor.map_id]
  exact tensorTwo_complex_scalar_zero (S.obj Z)

/-- **The actual mapped source-sequence morphism is zero at all six native homology objects.**

Both tensor endpoint maps are zero, and the original published native
mapped scalar cone square is zero. Hence native homology gives zero at
each of the six components of `tensorScalarSequenceMap`. This concerns the
actual cone of the mapped original comparison, without preserving original homology.

Source: actual zero endpoint/cone maps and native homology-map zero. -/
theorem tensorScalarSequenceMap_zero : tensorScalarSequenceMap = 0 := by
  apply ComposableArrows.hom_ext₅
  · change homologyMap (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z))) 0 = 0
    rw [tensorScalarEndpoint_zero, homologyMap_zero]
  · change homologyMap (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z))) 0 = 0
    rw [tensorScalarEndpoint_zero, homologyMap_zero]
  · change homologyMap (mappingCone.map (tensorComplex.map (comparison 4))
      (tensorComplex.map (comparison 4))
      (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
      (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
      (by rw [← tensorComplex.map_comp, originalScalarSquare, tensorComplex.map_comp])) 0 = 0
    rw [tensorTwo_native_scalar_square_zero, homologyMap_zero]
  · change homologyMap (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z))) 1 = 0
    rw [tensorScalarEndpoint_zero, homologyMap_zero]
  · change homologyMap (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z))) 1 = 0
    rw [tensorScalarEndpoint_zero, homologyMap_zero]
  · change homologyMap (mappingCone.map (tensorComplex.map (comparison 4))
      (tensorComplex.map (comparison 4))
      (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
      (tensorComplex.map (S.map ((2 : ℤ) • 𝟙 Z)))
      (by rw [← tensorComplex.map_comp, originalScalarSquare, tensorComplex.map_comp])) 1 = 0
    rw [tensorTwo_native_scalar_square_zero, homologyMap_zero]

/-- **Both actual native cone sequences are exact, despite the lost original source map.**

The original four comparison and its actual tensor image are each cochain
maps in the abelian integer-module category. Their native cone sequences
are separately exact. This proves no preservation of the original sequence's
homology or exactness by the nonflat tensor coefficient.

Source: native distinguished-cone six-term exactness for the two actual maps. -/
theorem original_and_tensor_sequences_exact :
    originalFourSequence.Exact ∧ tensorFourSequence.Exact :=
  ⟨nativeConeSixTerm_exact (comparison 4) 0,
    nativeConeSixTerm_exact (tensorComplex.map (comparison 4)) 0⟩

/-- **The actual nonflat tensor yields a genuine loss of a nonzero integer sequence morphism.**

Both native cone sequences are exact, the original scalar source-sequence
map has a nonzero cone component, and the actual mapped source-sequence map
is zero. The tensor coefficient has a genuine nonzero tensor unit and fails
original monomorphism preservation. All objects and maps retain the original
integer comparison, coefficient and native cone constructions.

Source: the actual sequence controls and published original tensor witnesses. -/
theorem genuine_nonflat_native_sequence_contrast :
    originalFourSequence.Exact ∧ tensorFourSequence.Exact ∧
      originalScalarSequenceMap.app (2 : Fin 6) ≠ 0 ∧ tensorScalarSequenceMap = 0 ∧
      tensorTwo_unit ≠ 0 ∧ ¬ tensorTwo.PreservesMonomorphisms :=
  ⟨original_and_tensor_sequences_exact.1, original_and_tensor_sequences_exact.2,
    originalScalarSequenceMap_cone_ne_zero, tensorScalarSequenceMap_zero,
    tensorTwo_unit_ne_zero, tensorTwo_not_preservesMonomorphisms⟩

end MathlibExtTest.NativeTensorConeSequence
