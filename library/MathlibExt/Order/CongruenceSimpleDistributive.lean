/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Lattice.Congruence
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Congruence-simple distributive lattices

In a distributive lattice, meeting with a fixed element is a lattice homomorphism.
If its kernel is equality, that element is greatest. If its kernel is universal,
the element is least. This argument needs no bounds on the lattice in advance.
-/

public section

namespace LatticeCon

/-- A distributive lattice $L$ is congruence-simple if and only if it has exactly two elements.
Here congruence-simplicity means that $L$ has at least two elements and every lattice congruence
on $L$ is either equality or the universal relation.

Source: G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser, 2011. -/
theorem congruenceSimple_iff_card_eq_two (L : Type*) [DistribLattice L] :
    (Nontrivial L ∧ ∀ c : LatticeCon L, c.r = Eq ∨ c.r = ⊤) ↔ Nat.card L = 2 := by
  simp only [Nat.card_eq_two_iff, Set.eq_univ_iff_forall, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, h⟩
    have extreme (a : L) : IsTop a ∨ IsBot a := by
      let f : LatticeHom L L :=
        { toFun := fun x ↦ x ⊓ a
          map_sup' := fun x y ↦ inf_sup_right x y a
          map_inf' := fun x y ↦ inf_inf_distrib_right x y a }
      rcases h (ker f) with hk | hk
      · left
        intro x
        have hx : (ker f).r (x ⊓ a) x := by
          change x ⊓ a ⊓ a = x ⊓ a
          rw [inf_assoc, inf_idem]
        rw [hk] at hx
        exact inf_eq_left.mp hx
      · right
        intro x
        have hx : (ker f).r x a := by rw [hk]; trivial
        change x ⊓ a = a ⊓ a at hx
        exact inf_eq_right.mp (hx.trans (inf_idem a))
    obtain ⟨x, y, hxy⟩ := hne.exists_pair_ne
    obtain ⟨a, b, hab⟩ : ∃ a b : L, a < b := ⟨x ⊓ y, x ⊔ y, inf_lt_sup.mpr hxy⟩
    have ha := (extreme a).resolve_left fun ht ↦ hab.not_ge (ht b)
    have hb := (extreme b).resolve_right fun hl ↦ hab.not_ge (hl a)
    refine ⟨a, b, hab.ne, fun z ↦ ?_⟩
    rcases extreme z with hz | hz
    · exact Or.inr (le_antisymm (hb z) (hz b))
    · exact Or.inl (le_antisymm (hz a) (ha z))
  · rintro ⟨a, b, hab, hL⟩
    refine ⟨⟨⟨a, b, hab⟩⟩, fun c ↦ ?_⟩
    by_cases h : c.r a b
    · right
      funext x y
      apply propext
      change c.r x y ↔ True
      rw [iff_true]
      rcases hL x with rfl | rfl <;> rcases hL y with rfl | rfl
      · exact c.refl _
      · exact h
      · exact c.symm h
      · exact c.refl _
    · left
      funext x y
      apply propext
      refine ⟨fun hxy ↦ ?_, by rintro rfl; exact c.refl _⟩
      rcases hL x with rfl | rfl <;> rcases hL y with rfl | rfl
      · rfl
      · exact (h hxy).elim
      · exact (h (c.symm hxy)).elim
      · rfl

end LatticeCon
