/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.MappedInjectiveTailHomologyReader

/-!
# Finite dimension kills an exact termwise-injective tail

Each exact cycle short-exact sequence shifts positive ordinary derivation by
one degree when its middle term is injective. Iterating a finite number of
steps turns a cycle's first derived object into a coefficient object above the
ordinary dimension bound. The mapped-tail cohomology reader then proves
vanishing above `b+d` for a termwise-injective complex with upper bound `b`.
No lower bound on the complex or convergence theorem is used.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- Finite exact cycle steps transfer coefficient vanishing back to the
current cycle object, using the positive connecting isomorphisms. -/
theorem isZero_rightDerived_cycles_of_finite_exact_tail (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (p k : ℕ) (i : ℤ) (hp : 0 < p)
    (hExact : ∀ j : ℤ, i-(k : ℤ) < j → j ≤ i → I.ExactAt j)
    (hpk : d < p+k) : IsZero ((F.rightDerived p).obj (I.cycles i)) := by
  induction k generalizing p i with
  | zero => exact hF p (by omega) _
  | succ k ih =>
    have hAt : I.ExactAt i := hExact i (by omega) (by omega)
    have hzero : I.iCycles (i-1) ≫ I.toCycles (i-1) i = 0 := by
      simpa only [sub_add_cancel] using I.iCycles_toCycles_succ_zero (i-1)
    let S := ShortComplex.mk (I.iCycles (i-1)) (I.toCycles (i-1) i) hzero
    have hS : S.ShortExact := by
      simpa only [S, sub_add_cancel] using I.cycleStep_shortExact_of_exactAt (i-1)
        (by simpa only [sub_add_cancel] using hAt)
    have hnext : IsZero ((F.rightDerived (p+1)).obj (I.cycles (i-1))) :=
      ih (p+1) (i-1) (by omega)
        (fun j hj hji => hExact j (by omega) (by omega)) (by omega)
    have h := F.isZero_rightDerived_of_injectiveMiddle_next S hS p hp hnext
    simpa only [S] using h

/-- Above the primitive ordinary dimension bound, the termwise mapped
injective complex has zero cohomology, even with an unbounded lower tail. -/
theorem isZero_mappedInjectiveTail_homology_of_coefficient_bound (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (I : CochainComplex C ℤ) [∀ j : ℤ, Injective (I.X j)]
    (b i : ℤ) [I.IsLE b] (hi : b+(d : ℤ) < i) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology i) := by
  have hAt : I.ExactAt i := I.exactAt_of_isLE b i (by omega)
  have hcycles : IsZero ((F.rightDerived 1).obj (I.cycles (i-1))) :=
    F.isZero_rightDerived_cycles_of_finite_exact_tail d hF I 1 d (i-1) (by omega)
      (fun j hj hji => I.exactAt_of_isLE b j (by omega)) (by omega)
  exact hcycles.of_iso (F.mappedInjectiveTailHomologyIso I i hAt)

end CategoryTheory.Functor
