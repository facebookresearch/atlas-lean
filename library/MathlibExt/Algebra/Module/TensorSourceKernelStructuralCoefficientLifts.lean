/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorSourceKernelCoefficientMaps
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Structural generator factors give actual coefficient lifts and invisible scalar differences

For an actual source map i:M→N, a surjective generator e:X→M and the literal
factor equation i∘e=s•q, a coefficient module killed by s makes the native source
tensor map zero. Surjective coefficient maps then lift every actual target
kernel class. No source section, flatness or expected tensor comparison is used.

Independently, a scalar annihilating M makes the coefficient difference s•f
invisible on the actual tensor kernel. This gives a precise coefficient-action
criterion, retaining the arbitrary commutative ring and independent worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uX uM uN uC uD

namespace MathlibExt.TensorSourceKernelCoefficients

variable {R : Type uR} [CommRing R]
variable {X : Type uX} [AddCommGroup X] [Module R X]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C : Type uC} [AddCommGroup C] [Module R C]
variable {D : Type uD} [AddCommGroup D] [Module R D]

/-- Fix an actual i:M→N, a surjective original generator e:X→M, a map q:X→N
and scalar s∈R with the literal factor i∘e=s•q. If s kills C, then the actual
native map i⊗id_C is zero. Every original tensor generator is retained.

Source: generator surjectivity, native tensor extensionality and scalar balancing. -/
theorem sourceTensor_zero_of_generator_factor (i : M →ₗ[R] N)
    (e : X →ₗ[R] M) (q : X →ₗ[R] N) (s : R)
    (he : Function.Surjective e) (hfactor : i.comp e = s • q)
    (hC : ∀ c : C, s • c = 0) : i.rTensor C = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro c
  obtain ⟨x, rfl⟩ := he m
  change i (e x) ⊗ₜ[R] c = 0
  have hx : i (e x) = s • q x :=
    congrArg (fun f : X →ₗ[R] N => f x) hfactor
  rw [hx, TensorProduct.smul_tmul, hC c, TensorProduct.tmul_zero]

/-- Retain i,e,q,s and the structural generator factor above. A surjective
coefficient f:C→D, with s killing C, lifts every actual target kernel class:
j_f:ker(i⊗id_C)→ker(i⊗id_D) is surjective. A lift is chosen individually, never
as an assumed source section or expected exactness result.

Source: the earned zero source tensor map and native `LinearMap.lTensor_surjective`. -/
theorem sourceTensorKernelCoefficientMap_surjective_of_generator_factor
    (i : M →ₗ[R] N) (e : X →ₗ[R] M) (q : X →ₗ[R] N) (s : R)
    (he : Function.Surjective e) (hfactor : i.comp e = s • q)
    (hC : ∀ c : C, s • c = 0) (f : C →ₗ[R] D) (hf : Function.Surjective f) :
    Function.Surjective (sourceTensorKernelCoefficientMap i f) := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective M hf y.val
  have hz := sourceTensor_zero_of_generator_factor i e q s he hfactor hC
  have hk : x ∈ (i.rTensor C).ker := by
    change (i.rTensor C) x = 0
    rw [hz, LinearMap.zero_apply]
  refine ⟨⟨x, hk⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- Fix s∈R annihilating the actual source module M and an original coefficient
map f:C→D. The native map id_M⊗(s•f) is zero, because the scalar moves to M.
The coefficient map f itself need not vanish, and no faithfulness is assumed.

Source: native tensor-map extensionality and `TensorProduct.smul_tmul`. -/
theorem coefficientTensor_smul_zero_of_source_annihilator
    (s : R) (hM : ∀ m : M, s • m = 0) (f : C →ₗ[R] D) : (s • f).lTensor M = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro c
  change m ⊗ₜ[R] (s • f c) = 0
  rw [← TensorProduct.smul_tmul, hM m, TensorProduct.zero_tmul]

/-- Fix any actual source map i:M→N, a scalar s annihilating M and f:C→D.
The actual kernel coefficient map j_(s•f) is zero, earned from the literal
source annihilator rather than a vanishing-map premise.

Source: the native restricted values and the earned scalar tensor vanishing. -/
theorem sourceTensorKernelCoefficientMap_smul_zero_of_source_annihilator
    (i : M →ₗ[R] N) (s : R) (hM : ∀ m : M, s • m = 0) (f : C →ₗ[R] D) :
    sourceTensorKernelCoefficientMap i (s • f) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (s • f).lTensor M x.val = 0
  rw [coefficientTensor_smul_zero_of_source_annihilator s hM f, LinearMap.zero_apply]

/-- For the same actual i and scalar source annihilator s, changing the original
coefficient map f by s•g leaves every actual tensor-kernel class map unchanged:
j_(f+s•g)=j_f. All coefficient maps and source modules remain explicit.

Source: the actual additive coefficient law and earned scalar invisibility. -/
theorem sourceTensorKernelCoefficientMap_add_smul_of_source_annihilator
    (i : M →ₗ[R] N) (s : R) (hM : ∀ m : M, s • m = 0) (f g : C →ₗ[R] D) :
    sourceTensorKernelCoefficientMap i (f + s • g) = sourceTensorKernelCoefficientMap i f := by
  rw [sourceTensorKernelCoefficientMap_add,
    sourceTensorKernelCoefficientMap_smul_zero_of_source_annihilator i s hM g, add_zero]

end MathlibExt.TensorSourceKernelCoefficients
