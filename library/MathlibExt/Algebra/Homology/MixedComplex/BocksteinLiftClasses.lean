/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinKernelLiftingDefect
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Ordinary and B-closed lifts of Bockstein classes

Exactness of the ordinary homology sequence supplies a middle-term homology
lift for every class in the Bockstein kernel. The B-closed lifting obstruction
vanishes precisely when a lift can be chosen in the kernel of B. The two
conditions are kept separate: exactness of ordinary homology does not imply
exactness after taking B kernels.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedComplex

universe v

variable {R : Type*} [Ring R]
  (S : ShortComplex (MixedComplex (ModuleCat.{v} R)))
  (hS : (S.map (underlyingFunctor (ModuleCat R))).ShortExact) (n : ℕ)

/-- The underlying third-term homology class of a Bockstein-kernel point. -/
def bocksteinKernelClass (x : bocksteinKernelCycles S hS n) :
    S.X₃.underlying.homology (n + 1) :=
  kernel.ι (S.X₃.homologyB (n + 1))
    (kernel.ι (bocksteinHomologyKernel S hS n) x)

/-- The underlying class of a B-closed lift is the third homology image. -/
lemma bocksteinKernelLift_class (y : homologyBKernel S.X₂ (n + 1)) :
    bocksteinKernelClass S hS n (bocksteinKernelLift S hS n y) =
      HomologicalComplex.homologyMap S.g.underlying (n + 1)
        (kernel.ι (S.X₂.homologyB (n + 1)) y) := by
  have h := congrArg (fun f => f y)
    (bocksteinKernelLift_ι S hS n)
  have hg := congrArg (fun f => f y) (homologyBKernelMap_ι S.g (n + 1))
  change kernel.ι (S.X₃.homologyB (n + 1))
      (homologyBKernelMap S.g (n + 1) y) =
    HomologicalComplex.homologyMap S.g.underlying (n + 1)
      (kernel.ι (S.X₂.homologyB (n + 1)) y) at hg
  exact (congrArg (kernel.ι (S.X₃.homologyB (n + 1))) h).trans hg

/-- The underlying homology class has zero ordinary Bockstein. -/
lemma bocksteinKernelClass_connecting (x : bocksteinKernelCycles S hS n) :
    NonsplitConnecting.connecting S hS n (bocksteinKernelClass S hS n x) = 0 := by
  have hz := congrArg (fun f => f x)
    (kernel.condition (bocksteinHomologyKernel S hS n))
  have hι := congrArg
    (fun f => f (kernel.ι (bocksteinHomologyKernel S hS n) x))
    (bocksteinHomologyKernel_ι S hS n)
  change kernel.ι (S.X₁.homologyB n)
      (bocksteinHomologyKernel S hS n
        (kernel.ι (bocksteinHomologyKernel S hS n) x)) =
    NonsplitConnecting.connecting S hS n (bocksteinKernelClass S hS n x) at hι
  rw [hz, map_zero] at hι
  exact hι.symm

/-- Every Bockstein-kernel point has an ordinary middle-term homology lift. -/
lemma bocksteinKernelClass_has_ordinary_lift (x : bocksteinKernelCycles S hS n) :
    ∃ y : S.X₂.underlying.homology (n + 1),
      HomologicalComplex.homologyMap S.g.underlying (n + 1) y =
        bocksteinKernelClass S hS n x :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (NonsplitConnecting.connecting_exact_right S hS n)
    (bocksteinKernelClass S hS n x) (bocksteinKernelClass_connecting S hS n x)

/-- A Bockstein-kernel point has a lift inside B-closed middle-term homology. -/
def BocksteinBClosedLiftable (x : bocksteinKernelCycles S hS n) : Prop :=
  ∃ y : homologyBKernel S.X₂ (n + 1), bocksteinKernelLift S hS n y = x

/-- A B-closed lift is a middle homology class killed by B with the prescribed image. -/
lemma bocksteinBClosedLiftable_iff_homology_class
    (x : bocksteinKernelCycles S hS n) :
    BocksteinBClosedLiftable S hS n x ↔
      ∃ y : S.X₂.underlying.homology (n + 1), S.X₂.homologyB (n + 1) y = 0 ∧
        HomologicalComplex.homologyMap S.g.underlying (n + 1) y =
          bocksteinKernelClass S hS n x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨kernel.ι (S.X₂.homologyB (n + 1)) y, ?_, ?_⟩
    · exact congrArg (fun f => f y) (kernel.condition (S.X₂.homologyB (n + 1)))
    · rw [← bocksteinKernelLift_class, hy]
  · rintro ⟨y, hyB, hyg⟩
    let z : homologyBKernel S.X₂ (n + 1) :=
      (ModuleCat.kernelIsoKer (S.X₂.homologyB (n + 1))).inv
        (⟨y, hyB⟩ : (S.X₂.homologyB (n + 1)).hom.ker)
    have hz : kernel.ι (S.X₂.homologyB (n + 1)) z = y := by
      exact congrArg
        (fun f => f (⟨y, hyB⟩ : (S.X₂.homologyB (n + 1)).hom.ker))
        (ModuleCat.kernelIsoKer_inv_kernel_ι (S.X₂.homologyB (n + 1)))
    refine ⟨z, ?_⟩
    apply (ModuleCat.mono_iff_injective
      (kernel.ι (bocksteinHomologyKernel S hS n))).mp (by infer_instance)
    apply (ModuleCat.mono_iff_injective
      (kernel.ι (S.X₃.homologyB (n + 1)))).mp (by infer_instance)
    change bocksteinKernelClass S hS n (bocksteinKernelLift S hS n z) =
      bocksteinKernelClass S hS n x
    rw [bocksteinKernelLift_class, hz, hyg]

/-- Vanishing of the lifting obstruction is precisely B-closed liftability. -/
lemma bocksteinKernelLiftingDefect_eq_zero_iff_liftable
    (x : bocksteinKernelCycles S hS n) :
    cokernel.π (bocksteinKernelLift S hS n) x = 0 ↔
      BocksteinBClosedLiftable S hS n x :=
  bocksteinKernelLiftingDefect_zero_iff S hS n x

/-- B-closed liftability is the range submodule of the middle-term lift. -/
def bocksteinLiftableSubmodule : Submodule R (bocksteinKernelCycles S hS n) :=
  (bocksteinKernelLift S hS n).hom.range

/-- A point is in the liftable submodule exactly when it has a B-closed lift. -/
lemma mem_bocksteinLiftableSubmodule (x : bocksteinKernelCycles S hS n) :
    x ∈ bocksteinLiftableSubmodule S hS n ↔ BocksteinBClosedLiftable S hS n x :=
  Iff.rfl

/-- The obstruction is the quotient by the submodule of B-closed lifts. -/
def bocksteinLiftingDefectQuotientIso :
    bocksteinKernelLiftingDefect S hS n ≅
      ModuleCat.of R
        (bocksteinKernelCycles S hS n ⧸ bocksteinLiftableSubmodule S hS n) :=
  ModuleCat.cokernelIsoRangeQuotient (bocksteinKernelLift S hS n)

/-- Liftability is preserved by a morphism of short exact mixed rows. -/
lemma BocksteinBClosedLiftable.map
    {T : ShortComplex (MixedComplex (ModuleCat.{v} R))}
    (hT : (T.map (underlyingFunctor (ModuleCat R))).ShortExact) (φ : S ⟶ T)
    {x : bocksteinKernelCycles S hS n} (hx : BocksteinBClosedLiftable S hS n x) :
    BocksteinBClosedLiftable T hT n (bocksteinKernelCyclesMap hS hT φ n x) := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨homologyBKernelMap φ.τ₂ (n + 1) y, ?_⟩
  have h := congrArg (fun f => f y) (bocksteinKernelLift_naturality hS hT φ n)
  change bocksteinKernelCyclesMap hS hT φ n (bocksteinKernelLift S hS n y) =
    bocksteinKernelLift T hT n (homologyBKernelMap φ.τ₂ (n + 1) y) at h
  exact h.symm.trans (congrArg (bocksteinKernelCyclesMap hS hT φ n) hy)

/-- A nonzero obstruction proves that no B-closed lift exists. -/
lemma not_BocksteinBClosedLiftable_of_projection_ne_zero
    (x : bocksteinKernelCycles S hS n)
    (hx : cokernel.π (bocksteinKernelLift S hS n) x ≠ 0) :
    ¬ BocksteinBClosedLiftable S hS n x :=
  fun h => hx ((bocksteinKernelLiftingDefect_eq_zero_iff_liftable S hS n x).mpr h)

end MixedComplex
