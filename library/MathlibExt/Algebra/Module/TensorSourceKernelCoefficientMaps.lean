/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Actual coefficient maps on the kernel of a source tensor inclusion

Fix a commutative ring R and an actual linear source map i:M→N. Every original
coefficient map f:C→D gives a linear map ker(i⊗id_C)→ker(i⊗id_D), by the native
commuting tensor square. The maps retain original tensor elements and obey
identity, ordered composition, zero, addition and scalar laws.

The coefficient and source modules have independent carrier universes. No
injectivity of i, flatness, expected kernel comparison or tensor faithfulness is
assumed. These are actual native kernels, not an expected derived model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uC uD uE

namespace MathlibExt.TensorSourceKernelCoefficients

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C : Type uC} [AddCommGroup C] [Module R C]
variable {D : Type uD} [AddCommGroup D] [Module R D]
variable {E : Type uE} [AddCommGroup E] [Module R E]

/-- Fix an actual source map i:M→ₗN and coefficient map f:C→ₗD over the arbitrary
commutative ring R. The native square i_D(f_M(x))=f_N(i_C(x)) carries the actual
kernel of i⊗id_C into the actual kernel of i⊗id_D, retaining x.

Source: native `rTensor_comp_lTensor`, `lTensor_comp_rTensor` and `LinearMap.restrict`. -/
def sourceTensorKernelCoefficientMap (i : M →ₗ[R] N) (f : C →ₗ[R] D) :
    (i.rTensor C).ker →ₗ[R] (i.rTensor D).ker :=
  (f.lTensor M).restrict (fun x hx => by
    change (i.rTensor D) ((f.lTensor M) x) = 0
    have hs := (LinearMap.rTensor_comp_lTensor M i f).trans
      (LinearMap.lTensor_comp_rTensor M i f).symm
    have hv : (i.rTensor D) ((f.lTensor M) x) =
        (f.lTensor N) ((i.rTensor C) x) :=
      congrArg (fun h : M ⊗[R] C →ₗ[R] N ⊗[R] D => h x) hs
    rw [hv, show (i.rTensor C) x = 0 from hx, map_zero])

/-- The actual coefficient kernel map retains the original tensor value
j_f(x)=f_M(x) in M⊗D, for x in ker(i⊗id_C).

Source: the native restricted linear-map value. -/
theorem sourceTensorKernelCoefficientMap_value (i : M →ₗ[R] N) (f : C →ₗ[R] D)
    (x : (i.rTensor C).ker) :
    (sourceTensorKernelCoefficientMap i f x).val = (f.lTensor M) x.val := rfl

/-- The coefficient identity induces the actual kernel identity j_id=id,
without any kernel or tensor comparison isomorphism premise.

Source: native `LinearMap.lTensor_id` and subtype equality. -/
theorem sourceTensorKernelCoefficientMap_id (i : M →ₗ[R] N) :
    sourceTensorKernelCoefficientMap i (LinearMap.id : C →ₗ[R] C) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (LinearMap.id : C →ₗ[R] C).lTensor M x.val = x.val
  rw [LinearMap.lTensor_id]

/-- Original coefficient maps f:C→D and g:D→E retain their order on actual
kernel tensors: j_(g∘f)=j_g∘j_f. All three coefficient worlds remain independent.

Source: native `LinearMap.lTensor_comp` and actual restricted values. -/
theorem sourceTensorKernelCoefficientMap_comp (i : M →ₗ[R] N)
    (f : C →ₗ[R] D) (g : D →ₗ[R] E) :
    sourceTensorKernelCoefficientMap i (g.comp f) =
      (sourceTensorKernelCoefficientMap i g).comp (sourceTensorKernelCoefficientMap i f) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (g.comp f).lTensor M x.val = (g.lTensor M) ((f.lTensor M) x.val)
  rw [LinearMap.lTensor_comp]

/-- The original zero coefficient map has zero actual kernel map j_0=0.
This is a value statement about the native kernel elements, not exactness.

Source: native `LinearMap.lTensor_zero` and actual restricted values. -/
theorem sourceTensorKernelCoefficientMap_zero (i : M →ₗ[R] N) :
    sourceTensorKernelCoefficientMap i (0 : C →ₗ[R] D) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (0 : C →ₗ[R] D).lTensor M x.val = 0
  rw [LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Actual coefficient sums retain their original kernel-map sum:
j_(f+g)=j_f+j_g, with the original source map i and both coefficient maps fixed.

Source: native `LinearMap.lTensor_add` and subtype equality. -/
theorem sourceTensorKernelCoefficientMap_add (i : M →ₗ[R] N)
    (f g : C →ₗ[R] D) :
    sourceTensorKernelCoefficientMap i (f + g) =
      sourceTensorKernelCoefficientMap i f + sourceTensorKernelCoefficientMap i g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (f + g).lTensor M x.val = (f.lTensor M) x.val + (g.lTensor M) x.val
  rw [LinearMap.lTensor_add]

/-- An actual scalar r∈R retains its original coefficient kernel action:
j_(r•f)=r•j_f. The arbitrary commutative ring and independent module worlds remain.

Source: native `LinearMap.lTensor_smul` and actual restricted tensor values. -/
theorem sourceTensorKernelCoefficientMap_smul (i : M →ₗ[R] N) (r : R)
    (f : C →ₗ[R] D) :
    sourceTensorKernelCoefficientMap i (r • f) = r • sourceTensorKernelCoefficientMap i f := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (r • f).lTensor M x.val = r • (f.lTensor M) x.val
  rw [LinearMap.lTensor_smul]

end MathlibExt.TensorSourceKernelCoefficients
