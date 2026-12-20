/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Kernel and cokernel defects of a morphism between exact rows

A morphism between exact short complexes, with an epimorphism at the end of the
source row and a monomorphism at the start of the target row, gives a canonical
Snake diagram. Its outer rows are the kernel and cokernel in the category of short
complexes. The connecting map and exact six-term sequence are the native Snake
construction. The displayed lifting law specifies the connecting map on actual
kernel representatives and compatible lifts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (φ : S ⟶ T)
variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

/-- The canonical Snake diagram of an ordinary row morphism.
The exact source row ends in an epimorphism and the exact target row begins in a
monomorphism. Both outer rows are constructed by native kernel and cokernel limits. -/
def morphismSnakeInput : SnakeInput C where
  L₀ := kernel φ
  L₁ := S
  L₂ := T
  L₃ := cokernel φ
  v₀₁ := kernel.ι φ
  v₁₂ := φ
  v₂₃ := cokernel.π φ
  w₀₂ := kernel.condition φ
  w₁₃ := cokernel.condition φ
  h₀ := kernelIsKernel φ
  h₃ := cokernelIsCokernel φ
  L₁_exact := hS
  epi_L₁_g := inferInstance
  L₂_exact := hT
  mono_L₂_f := inferInstance

/-- The kernel row of the canonical diagram is the native kernel of the row morphism. -/
@[simp] theorem morphismSnakeInput_L₀ :
    (morphismSnakeInput φ hS hT).L₀ = kernel φ := rfl

/-- The cokernel row of the canonical diagram is the native cokernel of the row morphism. -/
@[simp] theorem morphismSnakeInput_L₃ :
    (morphismSnakeInput φ hS hT).L₃ = cokernel φ := rfl

/-- The source-row comparison is exactly the original row morphism. -/
@[simp] theorem morphismSnakeInput_v₁₂ :
    (morphismSnakeInput φ hS hT).v₁₂ = φ := rfl

/-- The connecting morphism from the third kernel component to the first cokernel component. -/
abbrev morphismSnakeδ : (kernel φ).X₃ ⟶ (cokernel φ).X₁ :=
  (morphismSnakeInput φ hS hT).δ

/-- The native six-term sequence of kernel and cokernel defects of the row morphism. -/
abbrev morphismSnakeSequence : ComposableArrows C 5 :=
  (morphismSnakeInput φ hS hT).composableArrows

/-- The defect sequence is exact under the intrinsic exactness and endpoint hypotheses. -/
theorem morphismSnakeSequence_exact : (morphismSnakeSequence φ hS hT).Exact :=
  (morphismSnakeInput φ hS hT).snake_lemma

/-- Compatible lifts in the two ordinary rows determine the connecting morphism.
The first equality lifts a kernel representative through the source-row projection;
the second lifts its image through the target-row inclusion. -/
@[reassoc] theorem morphismSnakeδ_eq {A : C}
    (x₃ : A ⟶ (kernel φ).X₃) (x₂ : A ⟶ S.X₂) (x₁ : A ⟶ T.X₁)
    (h₂ : x₂ ≫ S.g = x₃ ≫ (kernel.ι φ).τ₃)
    (h₁ : x₁ ≫ T.f = x₂ ≫ φ.τ₂) :
    x₃ ≫ morphismSnakeδ φ hS hT = x₁ ≫ (cokernel.π φ).τ₁ :=
  (morphismSnakeInput φ hS hT).δ_eq x₃ x₂ x₁ h₂ h₁

/-- The kernel row's last arrow is killed by the connecting morphism. -/
@[reassoc] theorem morphismSnake_kernel_g_δ :
    (kernel φ).g ≫ morphismSnakeδ φ hS hT = 0 :=
  (morphismSnakeInput φ hS hT).L₀_g_δ

/-- The connecting morphism is killed by the cokernel row's first arrow. -/
@[reassoc] theorem morphismSnakeδ_cokernel_f :
    morphismSnakeδ φ hS hT ≫ (cokernel φ).f = 0 :=
  (morphismSnakeInput φ hS hT).δ_L₃_f

/-- Vanishing of the middle kernel defect makes the connecting morphism monic. -/
theorem morphismSnakeδ_mono (h : IsZero ((kernel φ).X₂)) :
    Mono (morphismSnakeδ φ hS hT) :=
  (morphismSnakeInput φ hS hT).mono_δ h

/-- Vanishing of the middle cokernel defect makes the connecting morphism epic. -/
theorem morphismSnakeδ_epi (h : IsZero ((cokernel φ).X₂)) :
    Epi (morphismSnakeδ φ hS hT) :=
  (morphismSnakeInput φ hS hT).epi_δ h

end CategoryTheory.ShortComplex
