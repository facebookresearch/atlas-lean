/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Peeling a bipartite graph without a one-sided four-edge path

When no four-edge simple path has both endpoints on the left, the edge count is at most the left
size plus twice the right size.
-/

@[expose] public section
open Finset

namespace MathlibExt.GraphTheory.HexagonFreeCount.HexagonPeeling

variable {A B : Type*} {R : A → B → Prop}

/-- **No four-edge path from left to left.** In a bipartite relation restricted to finite sets on
each side, there are no three distinct left vertices and two distinct right vertices forming an
alternating path from left to left. -/
def NoLeftPath (R : A → B → Prop) (s : Finset A) (t : Finset B) : Prop :=
  ∀ {a b c l r}, a ∈ s → b ∈ s → c ∈ s → l ∈ t → r ∈ t →
    a ≠ b → b ≠ c → a ≠ c → l ≠ r → R a l → R b l → R b r → R c r → False

private theorem NoLeftPath.mono {s s' : Finset A} {t t' : Finset B}
    (h : NoLeftPath R s t) (hs : s' ⊆ s) (ht : t' ⊆ t) : NoLeftPath R s' t' :=
  fun ha hb hc hl hr => h (hs ha) (hs hb) (hs hc) (ht hl) (ht hr)

private theorem impossible_core [DecidableRel R] {s : Finset A} {t : Finset B}
    (h : NoLeftPath R s t)
    (hs : s.Nonempty) (hl : ∀ a ∈ s, 1 < (t.bipartiteAbove R a).card)
    (hr : ∀ c ∈ t, 2 < (s.bipartiteBelow R c).card) : False := by
  classical
  obtain ⟨a, ha⟩ := hs
  obtain ⟨l, hl'⟩ := card_pos.mp (by have hd := hl a ha; omega : 0 < (t.bipartiteAbove R a).card)
  obtain ⟨hlt, hal⟩ := (mem_bipartiteAbove R).mp hl'
  have hd := hr l hlt
  obtain ⟨b, hb, hba⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a}) (t := s.bipartiteBelow R l) (by simp only [card_singleton]; omega)
  obtain ⟨hbs, hbl⟩ := (mem_bipartiteBelow R).mp hb
  obtain ⟨r, hr', hrl⟩ := exists_mem_notMem_of_card_lt_card
    (s := {l}) (t := t.bipartiteAbove R b) (by simpa using hl b hbs)
  obtain ⟨hrt, hbr⟩ := (mem_bipartiteAbove R).mp hr'
  have hab : a ≠ b := Ne.symm (by simpa using hba)
  obtain ⟨c, hc, hcab⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a, b}) (t := s.bipartiteBelow R r) (by simpa [hab] using hr r hrt)
  obtain ⟨hcs, hcr⟩ := (mem_bipartiteBelow R).mp hc
  simp only [mem_insert, mem_singleton, not_or] at hcab
  exact h ha hbs hcs hlt hrt hab (Ne.symm hcab.2) (Ne.symm hcab.1) (Ne.symm (by simpa using hrl))
    hal hbl hbr hcr

/-- **Bipartite minimum-degree core.** Let $a,b$ be natural numbers. If a relation on finite
parts $S,T$ has more than $a|S|+b|T|$ edges, there are subsets $X\subseteq S$ and $Y\subseteq T$
with $X$ nonempty, every vertex of $X$ having more than $a$ neighbors in $Y$, and every vertex
of $Y$ having more than $b$ neighbors in $X$. -/
theorem min_core (R : A → B → Prop) [DecidableRel R]
    (a b : ℕ) (s : Finset A) (t : Finset B)
    (big : a * s.card + b * t.card < ∑ x ∈ s, (t.bipartiteAbove R x).card) :
    ∃ X ⊆ s, ∃ Y ⊆ t, X.Nonempty ∧ (∀ x ∈ X, a < (Y.bipartiteAbove R x).card) ∧
      (∀ y ∈ Y, b < (X.bipartiteBelow R y).card) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp at big
  by_cases ha : ∃ x ∈ s, (t.bipartiteAbove R x).card ≤ a
  · obtain ⟨x, hx, hd⟩ := ha
    have he := sum_erase_add s (fun x => (t.bipartiteAbove R x).card) hx
    rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at big
    obtain ⟨X, hX, Y, hY, hc⟩ := min_core R a b (s.erase x) t (by omega)
    exact ⟨X, hX.trans (erase_subset ..), Y, hY, hc⟩
  by_cases hb : ∃ y ∈ t, (s.bipartiteBelow R y).card ≤ b
  · obtain ⟨y, hy, hd⟩ := hb
    have he := sum_erase_add t (fun y => (s.bipartiteBelow R y).card) hy
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← card_erase_add_one hy,
      Nat.mul_add, Nat.mul_one] at big
    obtain ⟨X, hX, Y, hY, hc⟩ := min_core R a b s (t.erase y)
      (by rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]; omega)
    exact ⟨X, hX, Y, hY.trans (erase_subset ..), hc⟩
  exact ⟨s, Subset.rfl, t, Subset.rfl, hs, fun x hx => Nat.lt_of_not_ge (fun h => ha ⟨x, hx, h⟩),
    fun y hy => Nat.lt_of_not_ge (fun h => hb ⟨y, hy, h⟩)⟩
termination_by s.card + t.card
decreasing_by
  all_goals
    classical
    first
    | exact Nat.add_lt_add_right (card_erase_lt_of_mem hx) _
    | exact Nat.add_lt_add_left (card_erase_lt_of_mem hy) _

/-- **One-sided path edge bound.** A bipartite relation on finite parts of sizes $s,t$ without a
four-edge simple path with both endpoints in the first part has at most $s+2t$ edges. -/
theorem edge_bound [DecidableRel R] (s : Finset A) (t : Finset B)
    (h : NoLeftPath R s t) : (∑ a ∈ s, (t.bipartiteAbove R a).card) ≤ s.card + 2 * t.card := by
  by_contra! big
  obtain ⟨X, hX, Y, hY, hn, hl, hr⟩ := min_core R 1 2 s t (by simpa only [one_mul] using big)
  exact impossible_core (h.mono hX hY) hn hl hr

end MathlibExt.GraphTheory.HexagonFreeCount.HexagonPeeling
