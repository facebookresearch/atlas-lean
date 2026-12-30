/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Source

/-!
# Sockets of the selector scaffold

Each site has two ordinary links and one more socket. When a link is missing from
the active graph, that socket is the one used for the matching between selectors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector

variable {k : ℕ} {arc : ℕ → ℕ → Bool} {x y z : Site}

/-- Every active link is present on the scaffold. -/
public theorem active_scaffold (h : active k arc x y) : scaffold k x y := by
  unfold scaffold active allowed at *
  simp only [ite_self, eq_self, and_true] at *
  tauto

/-- Adjacency on the scaffold is symmetric. -/
public theorem scaffold_symm (h : scaffold k x y) : scaffold k y x := by
  simp only [scaffold, active, allowed, near, ite_self, eq_self, and_true] at h ⊢
  grind

/-- On a nonempty array every scaffold edge joins opposite colors. -/
public theorem scaffold_color (hk : 0 < k) (h : scaffold k x y) : white x ≠ white y := by
  obtain ⟨a, i, p⟩ := x
  obtain ⟨b, j, q⟩ := y
  by_cases hab : a = b
  · subst b
    simp only [scaffold, active, near, forward, ne_eq, true_and, not_true_eq_false,
      false_and, or_false] at h
    have ne : light p ≠ light q := by
      intro e
      have eq := decide_eq_decide.mp e
      omega
    change (light p != a) ≠ (light q != a)
    cases a <;> simp [ne]
  · simp [scaffold, active, allowed, hab, leaf] at h
    have eq : light p = light q := by
      apply decide_eq_decide.mpr
      omega
    change (light p != a) ≠ (light q != b)
    rw [eq]
    cases light q <;> simp [hab]

/-- Socket indices lie below three. -/
public theorem slot_lt (x y : Site) : slot x y < 3 := by
  unfold slot
  dsimp only
  split_ifs <;> decide

/-- The neighbor at the specified socket. At a hexagon the first two links follow
the cycle backwards and forwards, respectively. -/
@[expose] public def link (k : ℕ) (x : Site) (c : ℕ) : Site :=
  let p := x.2.2
  let s := x.1
  let i := x.2.1
  if c = 0 then (s, i, if p = 0 then 1 else if p = 1 then 0 else if p = 2 then 6 * k - 2
    else if p % 6 = 3 then p + 5 else p - 1)
  else if c = 1 then
    if p = 0 then (!s, i, 0) else (s, i, if p = 1 then 3 else if p = 2 then 6 * k + 2
      else if p % 6 = 2 then p - 5 else p + 1)
  else if p = 0 then (!s, i, 2)
  else if p = 1 then (s, i, 5)
  else if p = 2 then (!s, i, 0)
  else if p % 6 = 0 then (!s, (p - 6) / 6, 6 * i + 6)
  else if p % 6 = 1 then (!s, (p - 7) / 6, leaf i)
  else (s, i, if p % 6 = 3 then (if p = 3 then 1 else p - 5)
    else if p % 6 = 4 then (if p + 5 < width k then p + 5 else 2)
    else if p % 6 = 5 then (if p = 5 then 1 else p - 3)
    else if p + 3 < width k then p + 3 else 2)

set_option maxHeartbeats 1500000 in
-- Check the three slots at the two ends and the six possible hexagon positions.
/-- Reading the socket of a scaffold edge between valid sites recovers the opposite site. -/
public theorem link_slot (hx : belongs k x) (hy : belongs k y) (h : scaffold k x y) :
    link k x (slot x y) = y := by
  obtain ⟨a, i, p⟩ := x
  obtain ⟨b, j, q⟩ := y
  simp only [belongs, width] at hx hy
  by_cases e : a = b
  · subst b
    simp only [scaffold, active, near, forward, ne_eq, true_and, not_true_eq_false,
      false_and, or_false] at h
    obtain ⟨rfl, h⟩ := h
    simp only [slot, link, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, width, leaf]
    split_ifs <;> simp only [Prod.mk.injEq, eq_self, true_and] <;>
      first | contradiction | omega | (simp only [↓reduceIte, *]; omega)
  · have eq : b = !a := Bool.eq_not_iff.mpr (Ne.symm e)
    subst b
    simp only [scaffold, active, Bool.eq_not_self, false_and, ne_eq, not_false_eq_true,
      leaf, allowed, ite_self, and_true, true_and, false_or] at h
    simp only [link, slot, ne_eq, Bool.eq_not_self, not_false_eq_true, ↓reduceIte, leaf, width,
      add_lt_add_iff_right]
    split_ifs <;> simp only [Prod.mk.injEq, eq_self, true_and] <;> first | contradiction | omega

set_option maxHeartbeats 1800000 in
-- Check validity and adjacency of all three links, including the end caps.
/-- Each of the three socket indices gives an edge with that index, between valid sites. -/
public theorem slot_link (hx : belongs k x) {c : ℕ} (hc : c < 3) :
    belongs k (link k x c) ∧ scaffold k x (link k x c) ∧ slot x (link k x c) = c := by
  obtain ⟨a, i, p⟩ := x
  simp only [belongs, width] at hx
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [link, width, leaf, Nat.reduceEqDiff, ↓reduceIte] <;> split_ifs
  all_goals
    simp only [belongs, width, scaffold, active, near, forward, leaf, allowed, slot, *,
      Bool.eq_not_self, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, ite_self,
      true_and, and_true, false_and, or_false, false_or, true_or, or_true, and_false,
      Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLeDiff, Nat.zero_mod]
  all_goals first | omega | (split_ifs <;> first | contradiction | omega)

/-- On a scaffold edge between valid sites the only forbidden case is socket 2 at
a site flagged as locked. -/
public theorem active_iff (hx : belongs k x) (hy : belongs k y) (h : scaffold k x y) :
    active k arc x y ↔ ¬ (locked arc x = true ∧ slot x y = 2) := by
  obtain ⟨a, i, p⟩ := x
  obtain ⟨b, j, q⟩ := y
  simp only [belongs, width] at hx hy
  by_cases e : a = b
  · subst b
    simp only [scaffold, active, near, forward, ne_eq, true_and, not_true_eq_false,
      false_and, or_false] at h
    simp only [active, h, near, forward, ne_eq, and_self, not_true_eq_false, true_and,
      false_and, or_false, locked, decide_eq_true_eq, slot, ↓reduceIte, not_and, true_iff]
    split_ifs <;> first | omega | simp
  · simp only [scaffold, active, e, false_and, ne_eq, not_false_eq_true, leaf, allowed,
      ite_self, and_true, true_and, false_or] at h
    simp only [active, e, false_and, ne_eq, not_false_eq_true, leaf, allowed, true_and,
      false_or, locked, decide_eq_true_eq, slot, ↓reduceIte, not_and]
    by_cases hp : p = 6 * j + 7
    · simp [hp]
      split_ifs <;> grind
    · split_ifs <;> omega

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
