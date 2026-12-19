/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinHomologyKernels
public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeClasses

/-!
# The obstruction to a B-closed Bockstein lift

The kernel of the restricted Bockstein contains every image from the middle
term's B-closed homology. The cokernel of that lift measures the failure to
choose a B-closed lift, even when the ordinary Bockstein vanishes. This
object and its projection are natural in short exact mixed-complex rows.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  (S : ShortComplex (MixedComplex C))
  (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ)

/-- The kernel of the Bockstein map on B-closed homology. -/
abbrev bocksteinKernelCycles : C :=
  kernel (bocksteinHomologyKernel S hS n)

/-- B-closed middle-term homology lifts to the kernel of the Bockstein. -/
def bocksteinKernelLift :
    homologyBKernel S.X₂ (n + 1) ⟶ bocksteinKernelCycles S hS n :=
  kernel.lift (bocksteinHomologyKernel S hS n)
    (homologyBKernelMap S.g (n + 1)) (homologyBKernelMap_comp_bockstein S hS n)

/-- The lift projects to the middle-to-third homology map. -/
@[reassoc (attr := simp)]
lemma bocksteinKernelLift_ι :
    bocksteinKernelLift S hS n ≫ kernel.ι (bocksteinHomologyKernel S hS n) =
      homologyBKernelMap S.g (n + 1) := by
  simp only [bocksteinKernelLift, kernel.lift_ι]

/-- The obstruction to lifting a Bockstein-closed class inside B-closed homology. -/
abbrev bocksteinKernelLiftingDefect : C :=
  cokernel (bocksteinKernelLift S hS n)

variable {S hS}

/-- A row morphism induces a map of Bockstein kernels. -/
def bocksteinKernelCyclesMap {T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinKernelCycles S hS n ⟶ bocksteinKernelCycles T hT n :=
  kernel.map (bocksteinHomologyKernel S hS n) (bocksteinHomologyKernel T hT n)
    (homologyBKernelMap φ.τ₃ (n + 1)) (homologyBKernelMap φ.τ₁ n)
    (bocksteinHomologyKernel_naturality hS hT φ n)

/-- The Bockstein-kernel map retains its third-term homology component. -/
@[reassoc (attr := simp)]
lemma bocksteinKernelCyclesMap_ι {T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinKernelCyclesMap hS hT φ n ≫
        kernel.ι (bocksteinHomologyKernel T hT n) =
      kernel.ι (bocksteinHomologyKernel S hS n) ≫
        homologyBKernelMap φ.τ₃ (n + 1) := by
  simp only [bocksteinKernelCyclesMap, kernel.map, kernel.lift_ι]

/-- The B-closed middle-term lift is natural in short exact row maps. -/
lemma bocksteinKernelLift_naturality {T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinKernelLift S hS n ≫ bocksteinKernelCyclesMap hS hT φ n =
      homologyBKernelMap φ.τ₂ (n + 1) ≫ bocksteinKernelLift T hT n := by
  apply (cancel_mono (kernel.ι (bocksteinHomologyKernel T hT n))).1
  rw [Category.assoc, bocksteinKernelCyclesMap_ι, ← Category.assoc,
    bocksteinKernelLift_ι, Category.assoc, bocksteinKernelLift_ι]
  rw [← homologyBKernelMap_comp, ← homologyBKernelMap_comp, φ.comm₂₃]

/-- A row morphism transports the obstruction to a B-closed lift. -/
def bocksteinKernelLiftingDefectMap {T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    bocksteinKernelLiftingDefect S hS n ⟶ bocksteinKernelLiftingDefect T hT n :=
  cokernel.map (bocksteinKernelLift S hS n) (bocksteinKernelLift T hT n)
    (homologyBKernelMap φ.τ₂ (n + 1)) (bocksteinKernelCyclesMap hS hT φ n)
    (bocksteinKernelLift_naturality hS hT φ n)

/-- Obstruction transport has the prescribed cokernel projection. -/
@[reassoc (attr := simp)]
lemma bocksteinKernelLiftingDefectMap_π {T : ShortComplex (MixedComplex C)}
    (hS : (S.map (underlyingFunctor C)).ShortExact)
    (hT : (T.map (underlyingFunctor C)).ShortExact) (φ : S ⟶ T) (n : ℕ) :
    cokernel.π (bocksteinKernelLift S hS n) ≫
        bocksteinKernelLiftingDefectMap hS hT φ n =
      bocksteinKernelCyclesMap hS hT φ n ≫
        cokernel.π (bocksteinKernelLift T hT n) := by
  simp only [bocksteinKernelLiftingDefectMap, cokernel.map, cokernel.π_desc]

/-- Jointly closed third-term cycles whose Bockstein is zero. -/
abbrev jointBocksteinCycles (S : ShortComplex (MixedComplex C))
    (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ) : C :=
  kernel (jointToHomologyBKernel S.X₃ (n + 1) ≫ bocksteinHomologyKernel S hS n)

/-- A jointly closed Bockstein cycle defines a point of the Bockstein kernel. -/
def jointBocksteinCyclesToKernel (S : ShortComplex (MixedComplex C))
    (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ) :
    jointBocksteinCycles S hS n ⟶ bocksteinKernelCycles S hS n :=
  kernel.map
    (jointToHomologyBKernel S.X₃ (n + 1) ≫ bocksteinHomologyKernel S hS n)
    (bocksteinHomologyKernel S hS n)
    (jointToHomologyBKernel S.X₃ (n + 1)) (𝟙 _) (by rw [Category.comp_id])

/-- The obstruction for a jointly closed third-term Bockstein cycle. -/
def jointBocksteinLiftObstruction (S : ShortComplex (MixedComplex C))
    (hS : (S.map (underlyingFunctor C)).ShortExact) (n : ℕ) :
    jointBocksteinCycles S hS n ⟶ bocksteinKernelLiftingDefect S hS n :=
  jointBocksteinCyclesToKernel S hS n ≫ cokernel.π (bocksteinKernelLift S hS n)

section Modules

variable {R : Type*} [Ring R]
  (S : ShortComplex (MixedComplex (ModuleCat.{v} R)))
  (hS : (S.map (underlyingFunctor (ModuleCat R))).ShortExact) (n : ℕ)

/-- Vanishing obstruction is equivalent to existence of a B-closed lift. -/
lemma bocksteinKernelLiftingDefect_zero_iff
    (x : bocksteinKernelCycles S hS n) :
    cokernel.π (bocksteinKernelLift S hS n) x = 0 ↔
      ∃ y : homologyBKernel S.X₂ (n + 1), bocksteinKernelLift S hS n y = x := by
  constructor
  · intro hx
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.cokernelSequence_exact (bocksteinKernelLift S hS n)) x hx
  · rintro ⟨y, hy⟩
    rw [← hy]
    have h := congrArg (fun f => f y) (cokernel.condition (bocksteinKernelLift S hS n))
    exact h

end Modules

end MixedComplex
