/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice

/-!
# The Kurosh–Ore theorem for modular lattices

`IsModularLattice.kurosh_ore` gives both the invariance of the number of terms and the exchange
property for finite irredundant joins of join-irreducible elements.

We count terms above a common base `b`. After exchanging `x` for `y`, we absorb `y` into the
base on both sides. Modularity transfers irreducibility to an interval twice: for `x` to find
`y`, then for `y` to keep the remaining terms irredundant.

Only the exchange clause needs a decision procedure for equality. Quantifying over it there
lets `Finset.erase` and `insert` use the caller's instance, even on a concrete finite lattice.
-/

namespace IsModularLattice

variable {L : Type*} [Lattice L] [IsModularLattice L] {a b x : L}

-- The top of [b, b ⊔ x] cannot be the join of two strictly smaller elements in the interval.
private lemma eq_or_eq_of_supIrred {u v : L} (hx : SupIrred x) (hbx : b ⊔ x = a)
    (hu : b ≤ u) (hv : b ≤ v) (huv : u ⊔ v = a) : u = a ∨ v = a := by
  have hu' : u ≤ a := le_sup_left.trans huv.le
  have hv' : v ≤ a := le_sup_right.trans huv.le
  have h : u ⊓ x ⊔ v = a := by
    rw [← sup_of_le_right hv, ← sup_assoc, sup_comm (u ⊓ x), inf_comm u,
      ← sup_inf_assoc_of_le x hu, hbx, inf_of_le_right hu', huv]
  have hmeet : u ⊓ x ⊔ v ⊓ x = x := by
    rw [inf_sup_inf_assoc, h, inf_of_le_right (le_sup_right.trans hbx.le)]
  rcases hx.2 hmeet with hux | hvx
  · exact Or.inl (hu'.antisymm (hbx.ge.trans (sup_le hu (inf_eq_right.mp hux))))
  · exact Or.inr (hv'.antisymm (hbx.ge.trans (sup_le hv (inf_eq_right.mp hvx))))

variable [OrderBot L] {s t : Finset L}

-- If x completes b to a, so does some member of any finite family completing b to a.
private lemma exists_replacement (hx : SupIrred x) (hbx : b ⊔ x = a) (hb : b ≠ a)
    (ht : b ⊔ t.sup id = a) : ∃ y ∈ t, b ⊔ y = a := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hb] at ht
  | insert y t _ ih =>
    rw [Finset.sup_insert, id_eq, sup_sup_distrib_left] at ht
    rw [Finset.exists_mem_insert]
    exact (eq_or_eq_of_supIrred hx hbx le_sup_left le_sup_left ht).imp_right ih

-- Only the family on the left needs to be irredundant.
private lemma card_le_of_irredundant_sup (hs : b ⊔ s.sup id = a) (ht : b ⊔ t.sup id = a)
    (hsmin : ∀ u ⊂ s, b ⊔ u.sup id ≠ a) (hsirr : ∀ z ∈ s, SupIrred z)
    (htirr : ∀ z ∈ t, SupIrred z) : s.card ≤ t.card := by
  classical
  induction s using Finset.induction_on generalizing b t with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sup_insert, id_eq, ← sup_assoc, sup_right_comm] at hs
    rw [Finset.forall_mem_insert] at hsirr
    have hrest := hsmin s (Finset.ssubset_insert hxs)
    have hsa : s.sup id ≤ a := le_sup_right.trans (le_sup_left.trans hs.le)
    obtain ⟨y, hyt, hy⟩ := exists_replacement (t := t) hsirr.1 hs hrest (by
      rw [sup_right_comm, ht, sup_of_le_left hsa])
    have hys : b ⊔ y ⊔ s.sup id = a := by rw [sup_right_comm, hy]
    have hyt' : b ⊔ y ⊔ (t.erase y).sup id = a := by
      rw [← Finset.insert_erase hyt, Finset.sup_insert, id_eq, ← sup_assoc] at ht
      exact ht
    rw [Finset.card_insert_of_notMem hxs, ← Finset.card_erase_add_one hyt]
    refine Nat.add_le_add_right (ih hys hyt' ?_ hsirr.2 fun z hz =>
      htirr z (Finset.mem_erase.mp hz).2) 1
    -- If y sufficed with just u, irreducibility above b ⊔ ⋁u would let us omit x or shrink s.
    intro u hu huy
    rw [sup_right_comm] at huy
    have hle := sup_le_sup_left (Finset.sup_mono (f := id) hu.1) b
    have hjoin : b ⊔ u.sup id ⊔ x ⊔ (b ⊔ s.sup id) = a := by
      rw [sup_right_comm, sup_of_le_right hle, hs]
    have hsub : insert x u ⊂ insert x s :=
      ⟨Finset.insert_subset_insert x hu.1,
        fun h => hu.2 ((Finset.insert_subset_insert_iff hxs).mp h)⟩
    apply hsmin _ hsub
    rw [Finset.sup_insert, id_eq, ← sup_assoc, sup_right_comm]
    exact (eq_or_eq_of_supIrred (htirr y hyt) huy le_sup_left hle hjoin).resolve_right hrest

/-- **Kurosh–Ore theorem.** Let $L$ be a modular lattice with least element $\bot$, the join of
the empty set. An element $p$ is join-irreducible if $p \ne \bot$ and $p = u \vee v$ implies
$p = u$ or $p = v$. A finite set with join $a$ is irredundant if no proper subset has join $a$.

Suppose $S$ and $T$ are irredundant finite sets of join-irreducible elements of $L$ with the
same join $a$. Then $|S| = |T|$. Moreover, for each $x \in S$ there is a $y \in T$ such that
$(S \setminus \{x\}) \cup \{y\}$ is irredundant and has join $a$.

Source: G. Birkhoff, *Lattice Theory*, 3rd ed., American Mathematical Society Colloquium
Publications 25, 1967 (Chapter III). -/
public theorem kurosh_ore (hs : s.sup id = a) (ht : t.sup id = a)
    (hsirr : ∀ x ∈ s, SupIrred x) (htirr : ∀ y ∈ t, SupIrred y)
    (hsmin : ∀ u ⊂ s, u.sup id ≠ a) (htmin : ∀ u ⊂ t, u.sup id ≠ a) :
    s.card = t.card ∧ ∀ [DecidableEq L], ∀ x ∈ s, ∃ y ∈ t,
      (insert y (s.erase x)).sup id = a ∧ ∀ u ⊂ insert y (s.erase x), u.sup id ≠ a := by
  have lower {u v : Finset L} (hu : u.sup id = a) (hv : v.sup id = a)
      (humin : ∀ w ⊂ u, w.sup id ≠ a) (huirr : ∀ z ∈ u, SupIrred z)
      (hvirr : ∀ z ∈ v, SupIrred z) : u.card ≤ v.card :=
    card_le_of_irredundant_sup (b := ⊥) (a := a) (by simpa using hu) (by simpa using hv)
      (by simpa using humin) huirr hvirr
  refine ⟨le_antisymm (lower hs ht hsmin hsirr htirr) (lower ht hs htmin htirr hsirr), ?_⟩
  intro _ x hx
  have hrest : (s.erase x).sup id ⊔ x = a := by
    rw [← Finset.insert_erase hx, Finset.sup_insert, id_eq, sup_comm] at hs
    exact hs
  obtain ⟨y, hy, hjoin⟩ := exists_replacement (t := t) (hsirr x hx) hrest
    (hsmin _ (Finset.erase_ssubset hx)) (by rw [ht, sup_of_le_right (le_sup_left.trans hrest.le)])
  refine ⟨y, hy, by rw [Finset.sup_insert, id_eq, sup_comm, hjoin], ?_⟩
  intro u hu hua
  have hsmall := (Finset.card_lt_card hu).trans_le ((Finset.card_insert_le y (s.erase x)).trans_eq
    (Finset.card_erase_add_one hx))
  apply hsmall.not_ge (lower hs hua hsmin hsirr ?_)
  intro z hz
  rcases Finset.mem_insert.mp (hu.1 hz) with rfl | h
  · exact htirr _ hy
  · exact hsirr z (Finset.mem_erase.mp h).2

end IsModularLattice
