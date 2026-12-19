/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.BocksteinLiftClasses

/-!
# Correcting an ordinary lift to a B-closed lift

Two ordinary middle-term homology lifts differ by a first-term homology
image. Consequently an ordinary lift can be made B-closed precisely when
its B image is the first-term image of a B boundary. This criterion uses
the homology maps and the ordinary long exact sequence; it does
not require a splitting or assert exactness of B kernels.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MixedComplex

universe v

variable {R : Type*} [Ring R]
  (S : ShortComplex (MixedComplex (ModuleCat.{v} R)))
  (hS : (S.map (underlyingFunctor (ModuleCat R))).ShortExact) (n : ℕ)

/-- An ordinary lift can be made B-closed exactly when its B image can be corrected. -/
lemma bocksteinBClosedLiftable_iff_correction
    (x : bocksteinKernelCycles S hS n) (y : S.X₂.underlying.homology (n + 1))
    (hyg : HomologicalComplex.homologyMap S.g.underlying (n + 1) y =
      bocksteinKernelClass S hS n x) :
    BocksteinBClosedLiftable S hS n x ↔
      ∃ a : S.X₁.underlying.homology (n + 1),
        HomologicalComplex.homologyMap S.f.underlying (n + 2)
          (S.X₁.homologyB (n + 1) a) = S.X₂.homologyB (n + 1) y := by
  rw [bocksteinBClosedLiftable_iff_homology_class]
  constructor
  · rintro ⟨y₀, hy₀B, hy₀g⟩
    have hdiff : HomologicalComplex.homologyMap S.g.underlying (n + 1) (y - y₀) = 0 := by
      rw [map_sub, hyg, hy₀g, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (NonsplitConnecting.homology_exact_middle S hS (n + 1)) (y - y₀) hdiff
    change HomologicalComplex.homologyMap S.f.underlying (n + 1) a = y - y₀ at ha
    have hB := congrArg (fun f => f a) (S.X₁.homologyB_naturality (n + 1) S.f)
    change S.X₂.homologyB (n + 1)
        (HomologicalComplex.homologyMap S.f.underlying (n + 1) a) =
      HomologicalComplex.homologyMap S.f.underlying (n + 2)
        (S.X₁.homologyB (n + 1) a) at hB
    rw [ha, map_sub, hy₀B, sub_zero] at hB
    exact ⟨a, hB.symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨y - HomologicalComplex.homologyMap S.f.underlying (n + 1) a, ?_, ?_⟩
    · have hB := congrArg (fun f => f a) (S.X₁.homologyB_naturality (n + 1) S.f)
      change S.X₂.homologyB (n + 1)
          (HomologicalComplex.homologyMap S.f.underlying (n + 1) a) =
        HomologicalComplex.homologyMap S.f.underlying (n + 2)
          (S.X₁.homologyB (n + 1) a) at hB
      rw [map_sub, hB, ha, sub_self]
    · have hfg := congrArg (fun f => f a)
        (((S.map (underlyingFunctor (ModuleCat R))).map
          (HomologicalComplex.homologyFunctor (ModuleCat R) (.down ℕ) (n + 1))).zero)
      change HomologicalComplex.homologyMap S.g.underlying (n + 1)
        (HomologicalComplex.homologyMap S.f.underlying (n + 1) a) = 0 at hfg
      rw [map_sub, hyg, hfg, sub_zero]

/-- An ordinary lift already killed by B supplies a B-closed lift. -/
lemma bocksteinBClosedLiftable_of_ordinary_lift_B_zero
    (x : bocksteinKernelCycles S hS n) (y : S.X₂.underlying.homology (n + 1))
    (hyg : HomologicalComplex.homologyMap S.g.underlying (n + 1) y =
      bocksteinKernelClass S hS n x)
    (hyB : S.X₂.homologyB (n + 1) y = 0) :
    BocksteinBClosedLiftable S hS n x :=
  (bocksteinBClosedLiftable_iff_homology_class S hS n x).mpr ⟨y, hyB, hyg⟩

/-- Changing an ordinary lift by a first-term image does not change liftability. -/
lemma bocksteinBClosedLiftable_correction_independent
    (x : bocksteinKernelCycles S hS n)
    (y y' : S.X₂.underlying.homology (n + 1))
    (hy : HomologicalComplex.homologyMap S.g.underlying (n + 1) y =
      bocksteinKernelClass S hS n x)
    (hy' : HomologicalComplex.homologyMap S.g.underlying (n + 1) y' =
      bocksteinKernelClass S hS n x) :
    (∃ a : S.X₁.underlying.homology (n + 1),
      HomologicalComplex.homologyMap S.f.underlying (n + 2)
        (S.X₁.homologyB (n + 1) a) = S.X₂.homologyB (n + 1) y) ↔
    ∃ a : S.X₁.underlying.homology (n + 1),
      HomologicalComplex.homologyMap S.f.underlying (n + 2)
        (S.X₁.homologyB (n + 1) a) = S.X₂.homologyB (n + 1) y' :=
  (bocksteinBClosedLiftable_iff_correction S hS n x y hy).symm.trans
    (bocksteinBClosedLiftable_iff_correction S hS n x y' hy')

end MixedComplex
