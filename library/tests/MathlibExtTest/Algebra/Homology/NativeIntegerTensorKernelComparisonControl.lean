/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NativeIntegerCokernelSequenceTensorControl
public import MathlibExt.Algebra.Homology.NativeFunctorComplexLocalCoefficientKernelCokernel

/-!
# Actual local kernel-comparison failure for the original integer coefficient

Multiplication by two has a zero original kernel. Tensor-right by
ZMod two kills the original map and retains a nonzero source. Its
native kernel comparison is therefore zero and non-epic. This proves
failure of preservation for the one actual parallel-pair diagram;
no global coefficient preservation or expected comparison result is
assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NativeIntegerTensorKernelComparisonControl

open CategoryTheory CategoryTheory.Limits
open NativeIntegerCokernelSequenceTensorControl

/-- The actual original integer kernel vanishes by the proved monicity of multiplication by two. -/
theorem original_kernel_isZero : IsZero (kernel twoMap) :=
  isZero_kernel_of_mono twoMap

/-- The original integer kernel inclusion is zero before coefficient mapping. -/
theorem original_kernel_inclusion_zero : kernel.ι twoMap = 0 :=
  kernel.ι_of_mono twoMap

/-- The native kernel comparison of the actual original integer map is zero after tensor mapping. -/
theorem tensor_kernelComparison_zero : kernelComparison twoMap H = 0 := by
  apply (cancel_mono (kernel.ι (H.map twoMap))).mp
  rw [kernelComparison_comp_ι, original_kernel_inclusion_zero,
    H.map_zero, Category.zero_comp]

/-- The native kernel inclusion of the mapped original map is an actual isomorphism. -/
theorem tensor_kernel_inclusion_isIso : IsIso (kernel.ι (H.map twoMap)) := by
  rw [tensor_twoMap_zero]
  infer_instance

/-- The actual target of the native original tensor kernel comparison is nonzero. -/
theorem tensor_kernel_not_isZero : ¬ IsZero (kernel (H.map twoMap)) := by
  intro h
  letI := tensor_kernel_inclusion_isIso
  have hz : IsZero (H.obj Z) :=
    IsZero.of_iso h (asIso (kernel.ι (H.map twoMap))).symm
  exact tensor_integer_not_isZero hz

/-- The actual native original tensor kernel comparison is not epic. -/
theorem tensor_kernelComparison_not_epi : ¬ Epi (kernelComparison twoMap H) := by
  intro h
  letI := h
  have hz : IsZero (kernel (H.map twoMap)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (kernelComparison twoMap H)).mp
    rw [tensor_kernelComparison_zero, Category.zero_comp]
  exact tensor_kernel_not_isZero hz

/-- The one actual parallel-pair diagram of the original integer map is not preserved. -/
theorem tensor_original_kernel_diagram_not_preserved :
    ¬ PreservesLimit (parallelPair twoMap 0) H := by
  intro h
  letI := h
  exact tensor_kernelComparison_not_epi inferInstance

/-- The actual native original tensor kernel comparison is not an isomorphism. -/
theorem tensor_kernelComparison_not_isIso :
    ¬ IsIso (kernelComparison twoMap H) := by
  intro h
  letI := h
  exact tensor_kernelComparison_not_epi inferInstance

end NativeIntegerTensorKernelComparisonControl
