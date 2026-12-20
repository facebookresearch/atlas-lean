/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeCanonicalSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Module representatives and corrections of ordinary row defects

Exactness at the third component kernel identifies zero connecting classes with
actual second-component kernel lifts. The native module kernel chart rewrites
this criterion in the original middle module. Once an original source-row lift
is chosen, its correction lies in the image of the first source-row arrow.
No projectivity or splitting premise is needed for these element statements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ModuleCat

universe uR uM

variable {R : Type uR} [Ring R]
variable {S T : ShortComplex (ModuleCat.{uM} R)} (φ : S ⟶ T)
variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

/-- A connecting class is zero exactly when its actual kernel point lifts through
 the second component-kernel map. -/
theorem rowMorphismDefect_zero_iff_kernelLift (x : kernel φ.τ₃) :
    morphismSnakeCanonicalδ φ hS hT x = 0 ↔
      ∃ y : kernel φ.τ₂, morphismSnakeKernelSecond φ y = x := by
  let U := morphismSnakeCanonicalLeftBoundaryRow φ hS hT
  have hU : U.Exact := morphismSnakeCanonicalLeftBoundaryRow_exact φ hS hT
  have he : Function.Exact U.f U.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact U).1 hU
  exact he x

/-- The native component kernel chart retains every original middle-module representative. -/
def rowMorphismDefectKernelPoint (y : S.X₂) (hy : φ.τ₂ y = 0) : kernel φ.τ₂ :=
  (ModuleCat.kernelIsoKer φ.τ₂).inv ⟨y, hy⟩

/-- The chosen native kernel point has precisely its original inclusion value. -/
theorem rowMorphismDefectKernelPoint_ι (y : S.X₂) (hy : φ.τ₂ y = 0) :
    kernel.ι φ.τ₂ (rowMorphismDefectKernelPoint φ y hy) = y := by
  exact congrArg (fun a : ModuleCat.of R φ.τ₂.hom.ker ⟶ S.X₂ => a ⟨y, hy⟩)
    (ModuleCat.kernelIsoKer_inv_kernel_ι φ.τ₂)

/-- The second kernel-component map keeps its original source-row projection value. -/
theorem rowMorphismDefectKernelSecond_ι (y : kernel φ.τ₂) :
    kernel.ι φ.τ₃ (morphismSnakeKernelSecond φ y) = S.g (kernel.ι φ.τ₂ y) := by
  exact congrArg (fun a : kernel φ.τ₂ ⟶ S.X₃ => a y)
    (kernel.lift_ι φ.τ₃ (kernel.ι φ.τ₂ ≫ S.g)
      (by simp only [Category.assoc, ← φ.comm₂₃, kernel.condition_assoc, Limits.zero_comp]))

/-- A zero connecting class has a lift in the original middle module that is killed
by the actual middle-component map. -/
theorem rowMorphismDefect_zero_iff_originalLift (x : kernel φ.τ₃) :
    morphismSnakeCanonicalδ φ hS hT x = 0 ↔
      ∃ y : S.X₂, φ.τ₂ y = 0 ∧ S.g y = kernel.ι φ.τ₃ x := by
  rw [rowMorphismDefect_zero_iff_kernelLift φ hS hT x]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨kernel.ι φ.τ₂ y, ?_, ?_⟩
    · exact congrArg (fun a : kernel φ.τ₂ ⟶ T.X₂ => a y) (kernel.condition φ.τ₂)
    · rw [← rowMorphismDefectKernelSecond_ι φ y, hy]
  · rintro ⟨y, hy, hg⟩
    let z := rowMorphismDefectKernelPoint φ y hy
    refine ⟨z, ?_⟩
    apply (ModuleCat.mono_iff_injective (kernel.ι φ.τ₃)).1 inferInstance
    rw [rowMorphismDefectKernelSecond_ι,
      rowMorphismDefectKernelPoint_ι, hg]

/-- A connecting class vanishes exactly when one chosen original row lift can be
corrected by the first source-row arrow to kill the middle coefficient map. -/
theorem rowMorphismDefect_zero_iff_correction (x : kernel φ.τ₃)
    (y₀ : S.X₂) (hy₀ : S.g y₀ = kernel.ι φ.τ₃ x) :
    morphismSnakeCanonicalδ φ hS hT x = 0 ↔
      ∃ a : S.X₁, φ.τ₂ (y₀ + S.f a) = 0 := by
  rw [rowMorphismDefect_zero_iff_originalLift φ hS hT x]
  constructor
  · rintro ⟨y, hy, hg⟩
    have hdiff : S.g (y - y₀) = 0 := by rw [map_sub, hg, hy₀, sub_self]
    have he : Function.Exact S.f S.g :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS
    obtain ⟨a, ha⟩ := (he (y - y₀)).1 hdiff
    refine ⟨a, ?_⟩
    have heq : y₀ + S.f a = y := by
      rw [ha]
      simpa only [sub_eq_add_neg, add_assoc] using add_sub_cancel_left y₀ y
    rw [heq]
    exact hy
  · rintro ⟨a, ha⟩
    refine ⟨y₀ + S.f a, ha, ?_⟩
    have hz : S.g (S.f a) = 0 :=
      congrArg (fun b : S.X₁ ⟶ S.X₃ => b a) S.zero
    rw [map_add, hz, add_zero, hy₀]

/-- Two successful corrections differ by an element killed by the first component map. -/
theorem rowMorphismDefect_correction_difference (y₀ : S.X₂) (a b : S.X₁)
    (ha : φ.τ₂ (y₀ + S.f a) = 0) (hb : φ.τ₂ (y₀ + S.f b) = 0) :
    φ.τ₁ (a - b) = 0 := by
  have hmid : φ.τ₂ (S.f (a - b)) = 0 := by
    have hdiff : φ.τ₂ (y₀ + S.f a) - φ.τ₂ (y₀ + S.f b) = 0 := by
      rw [ha, hb, sub_self]
    simpa only [map_add, map_sub, add_sub_add_left_eq_sub] using hdiff
  apply (ModuleCat.mono_iff_injective T.f).1 inferInstance
  have hcomm := congrArg (fun t : S.X₁ ⟶ T.X₂ => t (a - b)) φ.comm₁₂
  simpa only [map_zero] using hcomm.trans hmid

end ModuleCat
