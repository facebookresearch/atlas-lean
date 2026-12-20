/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonConnectingCriteria
public import MathlibExt.Algebra.Category.ModuleCat.TensorKernelComparison
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Kernel-comparison layers for two right tensor functors

An original epimorphism remains epic after either tensor functor. Both kernel comparisons are
epic, while their kernels can be nonzero. The six-term sequence consequently has zero right
terms and yields a short exact sequence of the three kernel defects. Flatness is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uQ uP

namespace ModuleCat

open CategoryTheory Limits

variable {R : Type uR} [CommRing R]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q]
  (P : Type uP) [AddCommGroup P] [Module R P]
  {M N : ModuleCat.{uM} R} (f : M ⟶ N)

local notation "F" => rightTensorFunctor (R := R) (uM := uM) Q
local notation "G" => rightTensorFunctor (R := R) (uM := max uM uQ) P
local notation "κ" => kernelComparison f F

/-- The three left terms of the tensor comparison sequence form their canonical short complex. -/
def rightTensorComparisonKernelComplex : ShortComplex (ModuleCat.{max uM uQ uP} R) :=
  (F.kernelComparisonSixTermSequence_exact G f).sc' 0 1 2

variable [Epi f]

/-- The mapped first comparison is epic because tensoring preserves epimorphisms. -/
theorem rightTensorComparisonMappedFirst_epi : Epi (G.map κ) := by
  letI : Epi κ := rightTensor_kernelComparison_epi (Q := Q) f
  exact rightTensorFunctor_map_epi (Q := P) κ

/-- The second kernel comparison is epic at the tensor image of the original epimorphism. -/
theorem rightTensorComparisonSecond_epi : Epi (kernelComparison (F.map f) G) := by
  letI : Epi (F.map f) := rightTensorFunctor_map_epi (Q := Q) f
  exact rightTensor_kernelComparison_epi (Q := P) (F.map f)

/-- The composite kernel comparison is epic, using the earned functor-composition formula. -/
theorem rightTensorComparisonComposite_epi : Epi (kernelComparison f (F ⋙ G)) := by
  letI : Epi (G.map κ) := rightTensorComparisonMappedFirst_epi Q P f
  letI : Epi (kernelComparison (F.map f) G) := rightTensorComparisonSecond_epi Q P f
  rw [kernelComparison_comp_functors]
  infer_instance

/-- The mapped first-comparison cokernel is zero at an original epimorphism. -/
theorem rightTensorComparisonMappedCokernel_isZero : IsZero (G.obj (cokernel κ)) := by
  letI : Epi κ := rightTensor_kernelComparison_epi (Q := Q) f
  exact G.map_isZero (isZero_cokernel_of_epi κ)

/-- The connecting morphism is zero because its target is the mapped zero cokernel. -/
theorem rightTensorComparisonConnecting_zero : F.kernelComparisonConnectingMap G f = 0 :=
  (rightTensorComparisonMappedCokernel_isZero Q P f).eq_of_tgt _ _

/-- The last kernel-defect map is epic, although its source and target need not be zero. -/
theorem rightTensorComparisonRightKernel_epi : Epi (F.kernelComparisonRightKernelMap G f) :=
  (F.kernelComparisonRightKernelMap_epi_iff_connecting_zero G f).2
    (rightTensorComparisonConnecting_zero Q P f)

/-- Two right tensor functors give a short exact sequence of their three kernel defects. -/
theorem rightTensorComparisonKernelComplex_shortExact :
    (rightTensorComparisonKernelComplex Q P f).ShortExact where
  exact := (F.kernelComparisonSixTermSequence_exact G f).exact' 0 1 2
  mono_f := by
    change Mono (F.kernelComparisonLeftKernelMap G f)
    infer_instance
  epi_g := by
    change Epi (F.kernelComparisonRightKernelMap G f)
    exact rightTensorComparisonRightKernel_epi Q P f

/-- The composite-comparison cokernel is zero without a flatness hypothesis. -/
theorem rightTensorComparisonCompositeCokernel_isZero :
    IsZero (cokernel (kernelComparison f (F ⋙ G))) := by
  letI : Epi (kernelComparison f (F ⋙ G)) := rightTensorComparisonComposite_epi Q P f
  exact isZero_cokernel_of_epi _

/-- The second-comparison cokernel is zero without a flatness hypothesis. -/
theorem rightTensorComparisonSecondCokernel_isZero :
    IsZero (cokernel (kernelComparison (F.map f) G)) := by
  letI : Epi (kernelComparison (F.map f) G) := rightTensorComparisonSecond_epi Q P f
  exact isZero_cokernel_of_epi _

end ModuleCat
