/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationCorrectionLiftFibers

/-!
# The full kernel ambiguity of presentation corrections

Exactness of the presentation identifies the kernel of its Hom restriction map
with kernel-valued Hom maps on the quotient object. The chart is earned by native
cokernel descent and epimorphism cancellation. It parametrizes every correction
relative to a fixed correction, retaining the original precomposition map and the
sign of the corresponding quotient-lift difference.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V : D} (B : U ⟶ V)

/-- Precomposition with the presentation quotient lands in the complete correction kernel. -/
def presentationKernelPrecomp :
    (S.X₃ ⟶ kernel B) →ₗ[ℤ] LinearMap.ker (S.presentationCorrectionMap B).hom :=
  (Linear.leftComp ℤ (kernel B) S.g).codRestrict _ (fun q => by
    change S.f ≫ (S.g ≫ q) = 0
    rw [← Category.assoc, S.zero, zero_comp])

/-- The correction-kernel inclusion retains the original quotient precomposition on
representatives. -/
@[simp]
theorem presentationKernelPrecomp_val (q : S.X₃ ⟶ kernel B) :
    (S.presentationKernelPrecomp B q).val = S.g ≫ q := rfl

/-- Every zero restriction descends uniquely through the actual presentation cokernel. -/
theorem presentationKernelPrecomp_bijective (hS : S.ShortExact) :
    Function.Bijective (S.presentationKernelPrecomp B) := by
  letI : Epi S.g := hS.epi_g
  constructor
  · intro q q' h
    apply (cancel_epi S.g).1
    exact congrArg Subtype.val h
  · intro k
    let t := CokernelCofork.ofπ k.val (show S.f ≫ k.val = 0 from k.property)
    refine ⟨hS.exact.gIsCokernel.desc t, Subtype.ext ?_⟩
    exact hS.exact.gIsCokernel.fac t WalkingParallelPair.one

/-- The native linear correction kernel is the complete quotient-object kernel Hom module. -/
def presentationCorrectionKernelEquiv (hS : S.ShortExact) :
    (S.X₃ ⟶ kernel B) ≃ₗ[ℤ] LinearMap.ker (S.presentationCorrectionMap B).hom :=
  LinearEquiv.ofBijective (S.presentationKernelPrecomp B)
    (S.presentationKernelPrecomp_bijective B hS)

/-- The earned kernel chart sends every Hom representative to its original quotient
precomposition. -/
@[simp]
theorem presentationCorrectionKernelEquiv_val (hS : S.ShortExact) (q : S.X₃ ⟶ kernel B) :
    (S.presentationCorrectionKernelEquiv B hS q).val = S.g ≫ q := rfl

/-- The inverse correction chart retains the entire original zero-restriction map. -/
@[reassoc]
theorem presentationCorrectionKernelEquiv_symm_g (hS : S.ShortExact)
    (k : LinearMap.ker (S.presentationCorrectionMap B).hom) :
    S.g ≫ (S.presentationCorrectionKernelEquiv B hS).symm k = k.val := by
  have h := (S.presentationCorrectionKernelEquiv B hS).apply_symm_apply k
  exact congrArg Subtype.val h

/-- The difference of two valid corrections has zero presentation restriction. -/
theorem presentationCorrectionDifference_zero
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k₀ : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk₀ : S.f ≫ k₀ = S.presentationKernelRestriction B y z hz) :
    S.f ≫ (k - k₀) = 0 := by
  rw [Preadditive.comp_sub, hk, hk₀, sub_self]

/-- The inverse kernel chart gives the unique quotient-object parameter of a correction
difference. -/
def presentationCorrectionParameter (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k₀ : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk₀ : S.f ≫ k₀ = S.presentationKernelRestriction B y z hz) : S.X₃ ⟶ kernel B :=
  (S.presentationCorrectionKernelEquiv B hS).symm
    ⟨k - k₀, S.presentationCorrectionDifference_zero B y z hz k k₀ hk hk₀⟩

/-- Every compatible correction is the fixed correction plus its unique quotient-kernel
parameter. -/
theorem presentationCorrectionParameter_reconstruct (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k₀ : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk₀ : S.f ≫ k₀ = S.presentationKernelRestriction B y z hz) :
    k₀ + S.g ≫ S.presentationCorrectionParameter B hS y z hz k k₀ hk hk₀ = k := by
  rw [presentationCorrectionParameter, S.presentationCorrectionKernelEquiv_symm_g]
  abel

/-- The quotient-kernel parameter is unique for the complete correction, without projectivity. -/
theorem presentationCorrectionParameter_unique (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k₀ : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk₀ : S.f ≫ k₀ = S.presentationKernelRestriction B y z hz)
    (q : S.X₃ ⟶ kernel B) (hq : k₀ + S.g ≫ q = k) :
    q = S.presentationCorrectionParameter B hS y z hz k k₀ hk hk₀ := by
  letI : Epi S.g := hS.epi_g
  apply (cancel_epi S.g).1
  have h := S.presentationCorrectionParameter_reconstruct B hS y z hz k k₀ hk hk₀
  exact add_left_cancel (hq.trans h.symm)

/-- The quotient lift changes by the negative of the full quotient-kernel parameter. -/
theorem presentationCorrectedLift_parameter (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y)
    (k k₀ : S.X₂ ⟶ kernel B)
    (hk : S.f ≫ k = S.presentationKernelRestriction B y z hz)
    (hk₀ : S.f ≫ k₀ = S.presentationKernelRestriction B y z hz) :
    S.presentationCorrectedLift B hS y z hz k hk =
      S.presentationCorrectedLift B hS y z hz k₀ hk₀ -
        S.presentationCorrectionParameter B hS y z hz k k₀ hk hk₀ ≫ kernel.ι B := by
  letI : Epi S.g := hS.epi_g
  apply (cancel_epi S.g).1
  rw [Preadditive.comp_sub, S.presentationCorrectedLift_g, S.presentationCorrectedLift_g,
    ← Category.assoc]
  have h := S.presentationCorrectionParameter_reconstruct B hS y z hz k k₀ hk hk₀
  have hc : k ≫ kernel.ι B = k₀ ≫ kernel.ι B +
      (S.g ≫ S.presentationCorrectionParameter B hS y z hz k k₀ hk hk₀) ≫ kernel.ι B := by
    have h' := congrArg (fun t => t ≫ kernel.ι B) h
    rw [Preadditive.add_comp] at h'
    exact h'.symm
  rw [hc]
  abel

end CategoryTheory.ShortComplex
