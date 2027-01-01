/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.KrullDimension

/-!
# Level gaps in finite posets

If two vertices at least two levels apart fail to be ordered, a longest chain ending at the
higher vertex contains a three-element chain incomparable with the lower vertex.

## References

* [M. Guay-Paquet, A. H. Morales and E. Rowland, *Structure and enumeration of (3+1)-free
  posets* (Proposition 2.5)][guayPaquetMoralesRowland2013].
-/

namespace Order

variable {P : Type*} [PartialOrder P] [Finite P]

private theorem height_finite (x : P) : height x < ⊤ := by
  let enumeration : Fintype P := Fintype.ofFinite P
  apply lt_of_le_of_lt (b := (Fintype.card P : ℕ∞))
  · apply height_le
    intro p _
    exact_mod_cast p.length_lt_card.le
  · exact ENat.natCast_lt_top _

private theorem height_toNat_cast (x : P) : ((height x).toNat : ℕ∞) = height x :=
  ENat.natCast_toNat (height_finite x).ne

/-- The natural-number height of an element of a finite poset increases strictly under strict
comparison. -/
public theorem height_toNat_strictMono : StrictMono (fun x : P => (height x).toNat) := by
  intro x y h
  apply ENat.natCast_lt_natCast.mp
  rw [height_toNat_cast, height_toNat_cast]
  exact height_strictMono h (height_finite x)

private theorem exists_lt_height_toNat_eq (y : P) (k : ℕ) (hk : k < (height y).toNat) :
    ∃ z < y, (height z).toNat = k := by
  have h : (k : ℕ∞) < height y := height_toNat_cast y ▸ ENat.natCast_lt_natCast.mpr hk
  obtain ⟨z, hz, hzk⟩ := (coe_lt_height_iff (height_finite y)).mp h
  exact ⟨z, hz, by rw [hzk, ENat.toNat_natCast]⟩

/-- In a finite poset, if `y` is at least two levels above `x` but `x` is not below `y`,
there is a chain `a < b < y` all three of whose elements are incomparable with `x`. -/
public theorem exists_three_chain_incomp_of_height_gap {x y : P}
    (hgap : (height x).toNat + 2 ≤ (height y).toNat) (hxy : ¬ x < y) :
    ∃ a b, a < b ∧ b < y ∧ (¬ a ≤ x ∧ ¬ x ≤ a) ∧ (¬ b ≤ x ∧ ¬ x ≤ b) ∧ (¬ y ≤ x ∧ ¬ x ≤ y) := by
  have hn : ¬ x ≤ y := fun h => hxy <| lt_of_le_of_ne h (fun he => by subst y; omega)
  obtain ⟨b, hby, hb⟩ := exists_lt_height_toNat_eq y ((height x).toNat + 1) (by omega)
  obtain ⟨a, hab, ha⟩ := exists_lt_height_toNat_eq b (height x).toNat (by omega)
  have inc (z : P) (hz : z ≤ y) (hk : (height x).toNat ≤ (height z).toNat) :
      ¬ z ≤ x ∧ ¬ x ≤ z := by
    refine ⟨fun h => ?_, fun h => hn (h.trans hz)⟩
    rcases lt_or_eq_of_le h with h | rfl
    · exact hk.not_gt (height_toNat_strictMono h)
    · exact hn hz
  exact ⟨a, b, hab, hby, inc a (hab.trans hby).le ha.ge, inc b hby.le (by omega),
    inc y le_rfl (by omega)⟩

end Order
