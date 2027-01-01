/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Fraction representatives and their common refinements

The numerator-denominator pairs for any weight in the Grothendieck group of a commutative monoid
form a filtered category under simultaneous multiplication. The monoid need not be cancellative.
-/

@[expose] public section

open CategoryTheory Algebra

universe u

namespace FractionDescent

variable {P : Type u} [CommMonoid P]

/-- A numerator and denominator representing a specified groupification weight. -/
structure Rep (w : GrothendieckGroup P) where
  /-- Numerator label. -/
  num : P
  /-- Denominator label. -/
  den : P
  /-- Clearing the denominator gives the numerator weight. -/
  spec : w * GrothendieckGroup.of den = GrothendieckGroup.of num

namespace Rep

variable {w : GrothendieckGroup P}

/-- Choose a fraction representing the given weight by the localization section. -/
noncomputable def chosen (w : GrothendieckGroup P) : Rep w :=
  let s := (Localization.monoidOf (⊤ : Submonoid P)).sec w
  ⟨s.1, s.2, Submonoid.LocalizationMap.sec_spec w⟩

/-- Multiply both entries by the same positive weight. -/
def stabilize (r : Rep w) (c : P) : Rep w where
  num := r.num * c
  den := r.den * c
  spec := by rw [map_mul, map_mul, ← mul_assoc, r.spec]

/-- A simultaneous multiplication of the numerator and denominator, including its label. -/
structure Arrow (r s : Rep w) where
  /-- Common multiplier. -/
  factor : P
  /-- Numerator compatibility. -/
  num : r.num * factor = s.num
  /-- Denominator compatibility. -/
  den : r.den * factor = s.den

/-- A refinement arrow is determined by its multiplier. -/
lemma Arrow.ext {r s : Rep w} {f g : Arrow r s} (h : f.factor = g.factor) : f = g := by
  cases f; cases g; congr

instance category : Category (Rep w) where
  Hom := Arrow
  id r := ⟨1, mul_one _, mul_one _⟩
  comp f g := ⟨f.factor * g.factor, by rw [← mul_assoc, f.num, g.num],
    by rw [← mul_assoc, f.den, g.den]⟩
  id_comp f := Arrow.ext (one_mul _)
  comp_id f := Arrow.ext (mul_one _)
  assoc f g h := Arrow.ext (mul_assoc _ _ _)

/-- The arrow to the representative obtained by multiplying by `c`. -/
def transition (r : Rep w) (c : P) : r ⟶ r.stabilize c := ⟨c, rfl, rfl⟩

private lemma common (r s : Rep w) : ∃ d : P, (r.num * s.den) * d = (s.num * r.den) * d := by
  have h : GrothendieckGroup.of (r.num * s.den) = GrothendieckGroup.of (s.num * r.den) := by
    rw [map_mul, map_mul, ← r.spec, ← s.spec, mul_right_comm]
  obtain ⟨d, hd⟩ := (Localization.monoidOf (⊤ : Submonoid P)).exists_of_eq h
  exact ⟨d, (mul_comm ..).trans (hd.trans (mul_comm ..))⟩

/-- Fraction representatives form a filtered category, without cancellation in `P`. -/
instance filtered : IsFiltered (Rep w) where
  nonempty := ⟨chosen w⟩
  cocone_objs r s := by
    obtain ⟨d, hd⟩ := common r s
    refine ⟨r.stabilize (s.den * d), transition r _, ⟨r.den * d, ?_, ?_⟩, trivial⟩
    · simpa only [stabilize, ← mul_assoc] using hd.symm
    · dsimp [stabilize]; ac_rfl
  cocone_maps {r s} f g := by
    refine ⟨s.stabilize r.den, transition s r.den, Arrow.ext ?_⟩
    change f.factor * r.den = g.factor * r.den
    simpa only [mul_comm r.den] using f.den.trans g.den.symm

end Rep
end FractionDescent

end
