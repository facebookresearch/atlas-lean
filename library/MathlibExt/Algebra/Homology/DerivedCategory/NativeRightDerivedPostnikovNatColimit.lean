/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovCanonicalInfinity
public import MathlibExt.CategoryTheory.Filtration.FullStepReindexColimit
import Mathlib.Tactic

/-!
# Countable exhaustion of the original Postnikov image filtration

The cuts a+k, k in Nat, retain the original spectral images and ordinary
cohomology target. The canonical cutoff max(n-a+1,0) reaches a full step,
so this actual countable diagram has the same ordinary colimit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- **Countable integer cuts.** The indexing functor sends k to a+k and
retains the original ordered cut maps.

Source: derived here. -/
def postnikovNatCutFunctor (a : ℤ) : ℕ ⥤ ℤ where
  obj k := a + k
  map {i j} f := homOfLE (by
    have h : (i : ℤ) ≤ j := by exact_mod_cast (leOfHom f)
    omega)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- **Original countable abutment filtration.** Reindex the canonical
integer truncation-image filtration at the actual cuts a+k.

Source: derived here. -/
def nativeRightDerivedPostnikovNatAbutment
    (X : DerivedCategory.Plus C) (n a : ℤ) : FilteredObject D ℕ :=
  (FilteredObject.reindexFunctor (postnikovNatCutFunctor a)).obj
    (F.nativeRightDerivedPostnikovFilteredObject X n)

/-- **Ordinary cohomology as countable colimit.** The canonical full cutoff
gives H^n(R^+F(X)) as the colimit of these original countable image terms.

Source: derived here. -/
def nativeRightDerivedPostnikovNatAbutmentIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) :
    IsColimit (Filtration.linearFullStepCocone
      (F.nativeRightDerivedPostnikovNatAbutment X n a).filtration) := by
  let k : ℕ := (n - a + 1).toNat
  letI : IsIso ((F.nativeRightDerivedPostnikovFilteredObject X n).
      filtration.ι.app (n + 1)) :=
    F.nativeRightDerivedPostnikovFilteredObject_ι_isIso X n (n + 1) (by omega)
  exact Filtration.reindexReachedFullStepIsColimit
    (F.nativeRightDerivedPostnikovFilteredObject X n) (n + 1)
    (postnikovNatCutFunctor a) k (by
      have h := finitePostnikovCanonicalCut_bound n a
      change n + 1 ≤ a + (k : ℤ)
      omega)

end CategoryTheory.Functor
