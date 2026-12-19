/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExtTest.Algebra.Homology.UnboundedOriginalScalarModelMaps
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Original nonzero monic homology maps lost under the nonflat coefficient

The original full scalar-two cochain map has nonzero monic native homology in
every integer degree, by its actual integral retained-model readout. After the
actual tensor-by-ZMod2 coefficient, the same original map becomes the zero
cochain map while the image complex retains nonzero all-degree model classes.

Its image homology map is therefore neither monic nor epic and is not a native
degreewise quasi-isomorphism. This contrasts with scalar-three QI creation,
without an exact tensor, flatness or expected homology-comparison shortcut.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

/-- The original retained scalar-two operator is monic over the integer
ring. Equality of its two original coordinates cancels the nonzero scalar,
with no injectivity or projectivity condition supplied as an assumption. -/
theorem retained_scalar_two_mono : Mono ((2 : ℤ) • (𝟙 retainedModule)) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  have h₁ : (2 : ℤ) * x.1 = 2 * y.1 := by
    simpa [zsmul_eq_mul] using congrArg Prod.fst h
  have h₂ : (2 : ℤ) * x.2 = 2 * y.2 := by
    simpa [zsmul_eq_mul] using congrArg Prod.snd h
  apply Prod.ext <;> omega

/-- Native homology of the original full scalar-two cochain operator is
monic in every unbounded degree. Its actual native model readout and unit are
invertible, and the original retained integer operator is monic; no faithfulness
of homology or coefficient comparison is required. -/
theorem original_full_scalar_two_homology_mono (i : ℤ) :
    Mono (homologyMap (fullScalarModel 2) i) := by
  haveI : Mono ((2 : ℤ) • (𝟙 retainedModule)) := retained_scalar_two_mono
  haveI : Mono (fullReadout i) := by
    unfold fullReadout retainedReadout
    infer_instance
  haveI : Mono (fullUnit i) := by
    unfold fullUnit retainedUnit
    infer_instance
  rw [fullScalarModel_homology]
  infer_instance

/-- The original scalar-two homology map is genuinely nonzero in every
integer degree. Reading its value on the actual first integral unit class
returns `(2,0)`, which differs from zero in the original retained module. -/
theorem original_full_scalar_two_homology_ne_zero (i : ℤ) :
    homologyMap (fullScalarModel 2) i ≠ 0 := by
  intro h
  have hr := fullScalarModel_readout 2 i (fullUnit i (1, 0))
  rw [h] at hr
  have hu := ConcreteCategory.congr_hom (fullUnit_readout i) (1, 0)
  change fullReadout i (fullUnit i (1, 0)) = (1, 0) at hu
  rw [map_zero, hu] at hr
  have hx := congrArg Prod.fst hr
  norm_num at hx

/-- The actual nonflat coefficient sends the original full scalar-two map
to zero as a cochain map. Its retained scalar map is the original scalar-two
identity, killed by the published native tensor-balance law; the full source
complex and both nonzero retained coordinates remain unchanged. -/
theorem tensor_full_scalar_two_zero :
    (F.mapHomologicalComplex (.up ℤ)).map (fullScalarModel 2) = 0 := by
  change (F.mapHomologicalComplex (.up ℤ)).map
    (projectionMap ≫ retainedScalarModel 2 ≫ inclusionMap) = 0
  rw [Functor.map_comp, Functor.map_comp, retainedScalarModel_eq_scalar,
    MathlibExtTest.NativeIntegerCone.tensorTwo_complex_scalar_zero, zero_comp, comp_zero]

/-- The native image-homology map of the same original scalar-two operator
is zero at every integer degree. This is the native homology image of the
proved original cochain-map equation, not an assumed zero model or exactness
claim on the tensor coefficient. -/
theorem tensor_full_scalar_two_homology_zero (i : ℤ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullScalarModel 2)) i = 0 := by
  rw [tensor_full_scalar_two_zero, homologyMap_zero]

/-- The zero image-homology map is neither monic nor epic in any degree.
The actual nonzero tensor model classes obstruct both properties, while the
original integral homology map is monic and nonzero; no nonzero-object premise
or preservation/reflection hypothesis is supplied. -/
theorem tensor_full_scalar_two_not_mono_not_epi (i : ℤ) :
    ¬ Mono (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullScalarModel 2)) i) ∧
      ¬ Epi (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (fullScalarModel 2)) i) := by
  have hm := tensor_native_nilpotent_not_mono i (0 : retainedModule ⟶ retainedModule) (by simp)
  have he := tensor_native_nilpotent_not_epi i (0 : retainedModule ⟶ retainedModule) (by simp)
  simpa only [tensor_full_scalar_two_homology_zero, fullOperatorMap_zero,
    Functor.map_zero, homologyMap_zero] using And.intro hm he

/-- The native tensor image of the original scalar-two map is not a
quasi-isomorphism in any integer degree. Its homology is zero on an actual
nonzero image object, so native degreewise invertibility would contradict the
proved non-Mono control. -/
theorem tensor_full_scalar_two_not_quasiIsoAt (i : ℤ) :
    ¬ QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map (fullScalarModel 2)) i := by
  intro h
  letI := h
  exact (tensor_full_scalar_two_not_mono_not_epi i).1 inferInstance

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
