/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Balanced

/-!
# Sharp native exactness criteria for actual finite-family comparisons

The actual kernel comparison is monic precisely when its original mapped
inclusion is monic, and epic precisely when its native comparison row is exact.
Dually, the quotient comparison is epic precisely when the original mapped
projection is epic, and monic precisely when its actual row is exact.

Balancedness gives the corresponding invertibility criteria. Every exactness
condition concerns the actual original row; none is supplied as a desired Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]

/-- Actual family-comparison monicity is exactly monicity of the original mapped inclusion. -/
theorem wideJointKernelComparison_mono_iff :
    Mono (wideJointKernelComparison F f K) ↔ Mono (F.map (wideJointKernelι f K)) := by
  constructor
  · intro h
    letI := h
    have hi : Mono (wideJointKernelComparison F f K ≫
        kernel.ι (Pi.lift (fun i => F.map (f i)))) := inferInstance
    simpa only [wideJointKernelComparison_ι] using hi
  · intro h
    letI := h
    refine ⟨fun {T} a b hab => ?_⟩
    apply (cancel_mono (F.map (wideJointKernelι f K))).mp
    calc
      a ≫ F.map (wideJointKernelι f K) =
          (a ≫ wideJointKernelComparison F f K) ≫
            kernel.ι (Pi.lift (fun i => F.map (f i))) := by
              rw [Category.assoc, wideJointKernelComparison_ι]
      _ = (b ≫ wideJointKernelComparison F f K) ≫
          kernel.ι (Pi.lift (fun i => F.map (f i))) := congrArg (fun m => m ≫ _) hab
      _ = b ≫ F.map (wideJointKernelι f K) := by
        rw [Category.assoc, wideJointKernelComparison_ι]

variable [(wideKernelComparisonRow F f K).HasHomology]

/-- Native exactness of the actual comparison row is precisely epic family comparison. -/
theorem wideKernelComparisonRow_exact_iff_epi :
    (wideKernelComparisonRow F f K).Exact ↔ Epi (wideJointKernelComparison F f K) :=
  (wideKernelComparisonRow F f K).exact_iff_epi_kernel_lift

variable [Balanced D]

/-- Actual invertibility is exactly original mapped monicity and native row exactness. -/
theorem wideJointKernelComparison_isIso_iff_exact :
    IsIso (wideJointKernelComparison F f K) ↔
      Mono (F.map (wideJointKernelι f K)) ∧ (wideKernelComparisonRow F f K).Exact := by
  rw [isIso_iff_mono_and_epi, wideJointKernelComparison_mono_iff,
    ← wideKernelComparisonRow_exact_iff_epi]

/-- The actual comparison is invertible precisely when its original mapped fork is limiting. -/
theorem wideJointKernelComparison_isIso_iff_native_fork :
    IsIso (wideJointKernelComparison F f K) ↔
      Nonempty (IsLimit (KernelFork.ofι (wideKernelComparisonRow F f K).f
        (wideKernelComparisonRow F f K).zero)) := by
  rw [wideJointKernelComparison_isIso_iff_exact, and_comm]
  exact (wideKernelComparisonRow F f K).exact_and_mono_f_iff_f_is_kernel

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]

/-- Actual quotient-comparison epicity is exactly epicity of its original mapped projection. -/
theorem wideJointCokernelComparison_epi_iff :
    Epi (wideJointCokernelComparison F f Q) ↔ Epi (F.map (wideJointCokernelπ f Q)) := by
  constructor
  · intro h
    letI := h
    have hi : Epi (cokernel.π (Sigma.desc (fun i => F.map (f i))) ≫
        wideJointCokernelComparison F f Q) := inferInstance
    simpa only [wideJointCokernelπ_comparison] using hi
  · intro h
    letI := h
    refine ⟨fun {T} a b hab => ?_⟩
    apply (cancel_epi (F.map (wideJointCokernelπ f Q))).mp
    calc
      F.map (wideJointCokernelπ f Q) ≫ a =
          cokernel.π (Sigma.desc (fun i => F.map (f i))) ≫
            (wideJointCokernelComparison F f Q ≫ a) := by
              rw [← Category.assoc, wideJointCokernelπ_comparison]
      _ = cokernel.π (Sigma.desc (fun i => F.map (f i))) ≫
          (wideJointCokernelComparison F f Q ≫ b) := congrArg (fun m => _ ≫ m) hab
      _ = F.map (wideJointCokernelπ f Q) ≫ b := by
        rw [← Category.assoc, wideJointCokernelπ_comparison]

variable [(wideCokernelComparisonRow F f Q).HasHomology]

/-- Native exactness of the actual quotient row is precisely monic family comparison. -/
theorem wideCokernelComparisonRow_exact_iff_mono :
    (wideCokernelComparisonRow F f Q).Exact ↔ Mono (wideJointCokernelComparison F f Q) :=
  (wideCokernelComparisonRow F f Q).exact_iff_mono_cokernel_desc

variable [Balanced D]

/-- Actual quotient-comparison invertibility is exactly row exactness and mapped epicity. -/
theorem wideJointCokernelComparison_isIso_iff_exact :
    IsIso (wideJointCokernelComparison F f Q) ↔
      (wideCokernelComparisonRow F f Q).Exact ∧ Epi (F.map (wideJointCokernelπ f Q)) := by
  rw [isIso_iff_mono_and_epi, ← wideCokernelComparisonRow_exact_iff_mono,
    wideJointCokernelComparison_epi_iff]

/-- The quotient comparison is invertible exactly when its actual mapped cofork is colimiting. -/
theorem wideJointCokernelComparison_isIso_iff_native_cofork :
    IsIso (wideJointCokernelComparison F f Q) ↔
      Nonempty (IsColimit (CokernelCofork.ofπ (wideCokernelComparisonRow F f Q).g
        (wideCokernelComparisonRow F f Q).zero)) := by
  rw [wideJointCokernelComparison_isIso_iff_exact]
  exact (wideCokernelComparisonRow F f Q).exact_and_epi_g_iff_g_is_cokernel

end Cokernel

end CategoryTheory.Limits.JointEquations

