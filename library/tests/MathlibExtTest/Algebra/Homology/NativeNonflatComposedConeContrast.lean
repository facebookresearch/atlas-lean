/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.NativeIntegerComposedHomologyReaders
public import MathlibExtTest.Algebra.Homology.NativeTensorModTwoConeControls

/-!
# A nonflat coefficient still composes native chain-level cone comparisons

The native tensor coefficient by `ℤ/2`, followed by the identity, satisfies the
additive chain-level cone-comparison composition. This statement does not use
exactness. Its actual image of scalar six and scalar negative two on the
original native integral cone is zero, although both original homology maps
are nonzero by the new literal cyclic observations.

The imported tensor module has an actual nonzero unit, loses a monomorphism,
and is nonflat. Those published controls are context, not copied proofs. No
short-complex homology comparison for this coefficient is assumed or claimed;
the exact-reader theorems retain their explicit preservation hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.NativeNonflatComposedConeContrast

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.NativeConeSequence
open MathlibExtTest.NativeIntegerCone
open MathlibExtTest.NativeIntegerComposedHomologyReaders

/-- This actual coefficient tensors integer modules by the native cyclic module
`ZMod 2` and then applies the identity coefficient. It is an additive native
functor with the imported nonflat and nonzero-unit controls, rather than an
assumed exact homology coefficient. -/
abbrev composedTensor : V ⥤ V := tensorTwo ⋙ 𝟭 V

/-- Native chain-level cone comparisons compose for the actual tensor and
identity coefficients. Only additivity is used: the statement retains the
actual cone of the mapped source and the native comparison maps and does not
assert any exact-functor homology comparison for the nonflat tensor. -/
theorem composed_tensor_chain_comparison {I J : CochainComplex V ℤ} (φ : I ⟶ J) :
    (mappingCone.mapHomologicalComplexIso φ composedTensor).hom =
      ((𝟭 V).mapHomologicalComplex (.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ tensorTwo).hom ≫
        (mappingCone.mapHomologicalComplexIso
          ((tensorTwo.mapHomologicalComplex (.up ℤ)).map φ) (𝟭 V)).hom :=
  NativeConeSquare.coefficient_composition tensorTwo (𝟭 V) φ

/-- The native inverse cone comparison also composes for the actual nonflat
tensor followed by the identity. This uses the new inverse chain-level law,
which needs no preservation of kernels or homology by the tensor coefficient. -/
theorem composed_tensor_inverse_chain_comparison {I J : CochainComplex V ℤ} (φ : I ⟶ J) :
    (mappingCone.mapHomologicalComplexIso φ composedTensor).inv =
      (mappingCone.mapHomologicalComplexIso
          ((tensorTwo.mapHomologicalComplex (.up ℤ)).map φ) (𝟭 V)).inv ≫
        ((𝟭 V).mapHomologicalComplex (.up ℤ)).map
          (mappingCone.mapHomologicalComplexIso φ tensorTwo).inv :=
  nativeConeComparison_comp_inv tensorTwo (𝟭 V) φ

/-- The actual image of scalar six on the original integral `Cone(4)` is the
zero chain map under the composed tensor coefficient. Write six as three times
two and use the imported native tensor annihilation of the actual scalar-two
chain map; no zero-complex or desired homology model is substituted. -/
theorem composed_tensor_scalar_six_chain_zero :
    (composedTensor.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 6) = 0 := by
  let A := composedTensor.mapHomologicalComplex (.up ℤ)
  have hs : scalarConeMap 4 6 = (3 : ℤ) • ((2 : ℤ) • 𝟙 (Cone 4)) := by
    norm_num [scalarConeMap_eq, smul_smul]
  have h2 : A.map ((2 : ℤ) • 𝟙 (Cone 4)) = 0 := by
    simpa only [] using tensorTwo_complex_scalar_zero (Cone 4)
  change A.map (scalarConeMap 4 6) = 0
  rw [hs, A.map_zsmul, h2, smul_zero]

/-- Scalar negative two is also the zero actual chain map after the tensor and
identity coefficients. The original sign is explicit as negative one times
the actual scalar-two map, and native additive functor transport preserves it. -/
theorem composed_tensor_scalar_negative_two_chain_zero :
    (composedTensor.mapHomologicalComplex (.up ℤ)).map (scalarConeMap 4 (-2)) = 0 := by
  let A := composedTensor.mapHomologicalComplex (.up ℤ)
  have hs : scalarConeMap 4 (-2) = (-1 : ℤ) • ((2 : ℤ) • 𝟙 (Cone 4)) := by
    norm_num [scalarConeMap_eq, smul_smul]
  have h2 : A.map ((2 : ℤ) • 𝟙 (Cone 4)) = 0 := by
    simpa only [] using tensorTwo_complex_scalar_zero (Cone 4)
  change A.map (scalarConeMap 4 (-2)) = 0
  rw [hs, A.map_zsmul, h2, smul_zero]

/-- In every integer degree, the actual scalar-six chain image induces the zero
native homology map. This reads homology of the mapped chain map; it does not
identify it with the tensor of the original homology object. -/
theorem composed_tensor_scalar_six_homology_zero (n : ℤ) :
    homologyMap ((composedTensor.mapHomologicalComplex (.up ℤ)).map
      (scalarConeMap 4 6)) n = 0 := by
  rw [composed_tensor_scalar_six_chain_zero, homologyMap_zero]

/-- In every integer degree, the actual scalar-negative-two chain image has
zero native homology map. The statement concerns the actual mapped complex,
without a preservation-of-homology assumption on the nonflat tensor. -/
theorem composed_tensor_scalar_negative_two_homology_zero (n : ℤ) :
    homologyMap ((composedTensor.mapHomologicalComplex (.up ℤ)).map
      (scalarConeMap 4 (-2))) n = 0 := by
  rw [composed_tensor_scalar_negative_two_chain_zero, homologyMap_zero]

/-- The original scalar-six homology map is nonzero but its actual image under
the tensor and identity chain coefficients has zero degree-zero homology map.
This pairs the literal original cyclic class with the actual mapped-chain
calculation; no comparison Iso for the nonflat coefficient is asserted. -/
theorem original_six_nonzero_composed_tensor_zero :
    H.map (scalarConeMap 4 6) ≠ 0 ∧
      homologyMap ((composedTensor.mapHomologicalComplex (.up ℤ)).map
        (scalarConeMap 4 6)) 0 = 0 :=
  ⟨original_scalar_six_nonzero, composed_tensor_scalar_six_homology_zero 0⟩

/-- The original signed scalar-negative-two homology map is nonzero while the
actual mapped-chain homology map is zero. The sign and original cone are
retained in both terms; the imported nonflat coefficient is not given an
exact-functor reader or an expected homology outcome. -/
theorem original_negative_two_nonzero_composed_tensor_zero :
    H.map (scalarConeMap 4 (-2)) ≠ 0 ∧
      homologyMap ((composedTensor.mapHomologicalComplex (.up ℤ)).map
        (scalarConeMap 4 (-2))) 0 = 0 :=
  ⟨original_scalar_negative_two_nonzero,
    composed_tensor_scalar_negative_two_homology_zero 0⟩

end MathlibExtTest.NativeNonflatComposedConeContrast
