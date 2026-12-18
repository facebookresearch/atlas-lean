/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomKernelPowerLayers
public import MathlibExt.CategoryTheory.Preadditive.EndHomRangePowerLayers
public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatShiftEndCoimageSupport

/-!
# Genuine nonflat nilpotent kernel and cokernel layer witnesses

The original integer module (ℤ/8)³ and its three-step shift are retained.
The actual identity Hom map lies in K₃ but not in K₂, giving a nonzero
kernel-layer class. The actual shift-square Hom map lies in I₂ but not I₃,
giving a nonzero range-layer class in the kernel of the backward cokernel map.

Both original graded-layer sequences are short exact. The terminal kernel
layer maps isomorphically to the actual second range because the actual third
range is zero. These are native quotient and sequence conclusions, not raw
support restatements or desired isomorphism premises.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.EndHom MathlibExtTest.NonflatShiftEndCoimageSupport

namespace MathlibExtTest.NonflatShiftExactPowerLayers

/-- **The original identity Hom map lies in the actual third shift kernel.**
The element is \(1_M\in K_3\), earned from the original equation \(s^3=0\).

**Context.** \(M=(\mathbb Z/8)^3\) is the original nonflat integer module;
the kernel is that of its actual native End-Hom operator.

Source: derived here. -/
def identityThirdKernel : (postOperator M (shiftEnd ^ 3)).ker :=
  ⟨𝟙 M, by
    change 𝟙 M ≫ (shiftEnd ^ 3).asHom = 0
    rw [shiftEnd_cube_zero]
    exact comp_zero⟩

/-- **The actual terminal kernel-layer class is the original identity class.**
The element \(u\in K_3/K_2\) is the class of the original identity Hom map.

**Context.** The layer denominator is the actual previous kernel inside
the actual next kernel, using the native quotient object.

Source: derived here. -/
def identityTerminalKernelClass : kernelLayerObject M shiftEnd 2 :=
  Submodule.Quotient.mk identityThirdKernel

/-- **The actual terminal kernel-layer identity class is nonzero.**
One has \(u\ne0\), because \(P_{s^2}(1_M)=s^2.asHom\ne0\).

**Context.** The original shift square is a proved nonzero native End
value; no quotient nonzero or exact-boundary outcome is assumed.

Source: derived here. -/
theorem identityTerminalKernelClass_nonzero : identityTerminalKernelClass ≠ 0 := by
  intro h
  have hk := Submodule.Quotient.mk_eq_zero.mp h
  change postOperator M (shiftEnd ^ 2) (𝟙 M) = 0 at hk
  apply shiftEnd_square_nonzero
  apply End.ext
  simpa only [postOperator_apply, Category.id_comp] using hk

/-- **The terminal layer map retains the actual original shift-square Hom value.**
The underlying value of \(\ell_2(u)\) is \(s^2.asHom\).

**Context.** The native quotient lift retains the original identity
representative and actual second operator, not a replacement range chart.

Source: derived here. -/
theorem identityTerminalKernelClass_image :
    (kernelLayerToRange M shiftEnd 2 identityTerminalKernelClass : M ⟶ M) =
      (shiftEnd ^ 2).asHom := by
  change 𝟙 M ≫ (shiftEnd ^ 2).asHom = (shiftEnd ^ 2).asHom
  exact Category.id_comp _

/-- **The actual original third shift range is zero.**
The module object \(I_3\) is zero, since its actual operator is zero.

**Context.** Every retained range witness maps to zero by the original
cube relation; no expected zero-object factory is an input.

Source: derived here. -/
theorem original_third_range_isZero : IsZero (rangeObject M (shiftEnd ^ 3)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext y
  apply Subtype.ext
  rcases y.property with ⟨f, hf⟩
  rw [shiftEnd_cube_zero, postOperator_zero, LinearMap.zero_apply] at hf
  exact hf.symm

/-- **The actual terminal kernel layer maps isomorphically to the second range.**
The original map \(\ell_2:K_3/K_2\to I_2\) is an isomorphism.

**Context.** The graded sequence is proved short exact and its actual
right range object is zero. The native short-exact isomorphism criterion
earns this conclusion; no desired layer comparison is a premise.

Source: derived here. -/
theorem original_terminal_layer_isIso :
    IsIso ((kernelLayerRangeSequence M shiftEnd 2).f) := by
  exact (kernelLayerRangeSequence_shortExact (X := M) shiftEnd 2).isIso_f_iff.mpr
    original_third_range_isZero

/-- **The original shift square is an actual second-range witness.**
The element \(v\in I_2\) is \(s^2.asHom=P_{s^2}(1_M)\).

Source: derived here. -/
def squareSecondRange : (postOperator M (shiftEnd ^ 2)).range :=
  ⟨(shiftEnd ^ 2).asHom, 𝟙 M, Category.id_comp _⟩

/-- **The actual terminal range-layer class retains that original square.**
The class \(v\in I_2/I_3\) is the native quotient class of the original square map.

Source: derived here. -/
def squareTerminalRangeClass : rangeLayerObject M shiftEnd 2 :=
  Submodule.Quotient.mk squareSecondRange

/-- **The actual terminal range-layer square class is nonzero.**
One has \(v\ne0\), because \(I_3\) is the actual zero range but
the original shift square is nonzero.

**Context.** A hypothetical quotient-zero class would supply an actual
third-operator range witness; the original cube relation contradicts it.

Source: derived here. -/
theorem squareTerminalRangeClass_nonzero : squareTerminalRangeClass ≠ 0 := by
  intro h
  have hr := Submodule.Quotient.mk_eq_zero.mp h
  change (shiftEnd ^ 2).asHom ∈ (postOperator M (shiftEnd ^ 3)).range at hr
  rcases hr with ⟨f, hf⟩
  rw [shiftEnd_cube_zero, postOperator_zero, LinearMap.zero_apply] at hf
  apply shiftEnd_square_nonzero
  apply End.ext
  exact hf.symm

/-- **The actual terminal range-layer image is nonzero in the third cokernel.**
The native map \(j_2\) sends the original nonzero range-layer class
to a nonzero element of \(C_3\).

**Context.** Injectivity of the actual graded-layer map has been proved
from its precise native quotient kernel; no nonzero target outcome is assumed.

Source: derived here. -/
theorem squareTerminalRangeClass_cokernel_image_nonzero :
    rangeLayerToCokernel M shiftEnd 2 squareTerminalRangeClass ≠ 0 := by
  intro h
  apply squareTerminalRangeClass_nonzero
  apply rangeLayerToCokernel_injective shiftEnd 2
  rw [h, map_zero]

/-- **The actual backward cokernel map kills that retained original square class.**
One has \(b_2(j_2(v))=0\), while \(j_2(v)\ne0\).

**Context.** The original second-range value is zero in the original
second cokernel; the native quotient factor retains the same Hom representative.

Source: derived here. -/
theorem squareTerminalRangeClass_backward_cokernel_zero :
    decreasePowerCokernel M shiftEnd 2
      (rangeLayerToCokernel M shiftEnd 2 squareTerminalRangeClass) = 0 := by
  change (Submodule.Quotient.mk ((shiftEnd ^ 2).asHom) : Cokernel M (shiftEnd ^ 2)) = 0
  exact Submodule.Quotient.mk_eq_zero.mpr squareSecondRange.property

/-- **Both actual original terminal graded-layer sequences are short exact.**
The sequences \(K_3/K_2\to I_2\to I_3\) and \(I_2/I_3\to C_3\to C_2\)
retain their actual maps and are short exact.

**Context.** They apply the proved general native layer sequences to
the original nonflat shift, without splitting or exactness outcome premises.

Source: derived here. -/
theorem original_terminal_layer_sequences_shortExact :
    (kernelLayerRangeSequence M shiftEnd 2).ShortExact ∧
      (rangeLayerCokernelSequence M shiftEnd 2).ShortExact :=
  ⟨kernelLayerRangeSequence_shortExact _ _, rangeLayerCokernelSequence_shortExact _ _⟩

end MathlibExtTest.NonflatShiftExactPowerLayers
