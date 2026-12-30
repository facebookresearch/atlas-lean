/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range

/-!
# A selector built from a row of hexagons

Each selector starts at a bridge vertex 0 joined to a fork 1. Two rails run from the
fork through the hexagons and end at vertex 2. Hexagon `j` has consecutive labels
`6j + 3` through `6j + 8`. The two left contacts are at offsets 0 and 2, the right
contacts at offsets 1 and 5. Offset 4 is the output for arc `j`. A traversal goes
through each earlier hexagon, turns around at the end of the rails and finishes at
the chosen output. Apart from 0 the two color classes have equal size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Selector

/-- Number of positions in one selector, including the bridge vertex. -/
@[expose] public def width (k : ℕ) : ℕ := 6 * k + 3

/-- Position of the contact for the arc indexed by `j`. -/
@[expose] public def leaf (j : ℕ) : ℕ := 6 * j + 7

/-- The color of the bridge, the end of the rails and the output contacts. -/
@[expose] public def light (p : ℕ) : Bool :=
  decide (p = 0 ∨ p = 2 ∨ (3 ≤ p ∧ p % 2 = 1))

/-- For a selector with `k ≥ 1` hexagons, the internal edges in increasing label order.
Both endpoints must separately be restricted to the range `0, …, 6k + 2`. -/
@[expose] public def forward (k u v : ℕ) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 3 ∨ v = 5)) ∨
  (u = 2 ∧ (v + 2 = 6 * k ∨ v = 6 * k + 2)) ∨
  (3 ≤ u ∧ ((u % 6 ≠ 2 ∧ v = u + 1) ∨ (u % 6 = 3 ∧ v = u + 5) ∨
    (u % 6 = 4 ∧ v = u + 5) ∨ (u % 6 = 2 ∧ v = u + 3)))

/-- The symmetric relation on positions coming from `forward`. -/
@[expose] public def near (k u v : ℕ) : Prop := forward k u v ∨ forward k v u

private theorem six (s : ℕ) : List.range' s 6 = [s, s + 1, s + 2, s + 3, s + 4, s + 5] := rfl

/-- The two rails beyond position `j` can be traversed in opposite directions. -/
private theorem turn (j n : ℕ) : ∃ p : List ℕ,
    p.Perm (2 :: List.range' (6 * (j + 1) + 3) (6 * n)) ∧
    ((6 * j + 8) :: (p ++ [6 * j + 4])).IsChain (near (j + 1 + n)) := by
  induction n generalizing j with
  | zero =>
    refine ⟨[2], by simp, ?_⟩
    change [6 * j + 8, 2, 6 * j + 4].IsChain (near (j + 1))
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨.inr (.inr (.inr (.inl ⟨rfl, .inr (by omega)⟩))),
      .inl (.inr (.inr (.inl ⟨rfl, .inl (by omega)⟩))), List.isChain_singleton _⟩
  | succ n ih =>
    obtain ⟨p, hp, h⟩ := ih (j + 1)
    let a := 6 * (j + 1) + 3
    refine ⟨[a + 2, a + 3, a + 4, a + 5] ++ p ++ [a + 1, a], ?_, ?_⟩
    · rw [show 6 * (n + 1) = 6 + 6 * n by omega, ← List.range'_append_1,
        List.perm_iff_count]
      intro u
      simp only [six, List.count_append, List.count_cons, List.count_nil, hp.count_eq,
        Nat.zero_add, show 6 * (j + 1 + 1) + 3 = a + 6 by omega,
        ← show a = 6 * (j + 1) + 3 from rfl]
      omega
    · rw [show j + 1 + n.succ = j + 1 + 1 + n by omega]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
        List.isChain_cons_cons, List.isChain_cons_split]
      refine ⟨?_, ?_, ?_, ?_, h, ?_⟩ <;>
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, a, near, forward] <;>
        omega

set_option maxHeartbeats 600000 in
-- Check the six local edge cases in each of the forward and return traversals.
/-- A selector with `k` hexagons has a simple spanning path from 0
to any output `j < k`. -/
public theorem path {k j : ℕ} (hj : j < k) : ∃ p : List ℕ,
    p.Perm (List.range (width k)) ∧ p.IsChain (near k) ∧
    p.head? = some 0 ∧ p.getLast? = some (leaf j) := by
  have before (m : ℕ) : ∃ l : List ℕ, l.Perm (1 :: List.range' 3 (6 * m)) ∧
      l.head? = some 1 ∧ (l ++ [6 * m + 3]).IsChain (near k) := by
    induction m with
    | zero =>
      refine ⟨[1], by simp, rfl, ?_⟩
      simp [near, forward]
    | succ m ih =>
      obtain ⟨l, hl, hh, hc⟩ := ih
      let a := 6 * m + 3
      refine ⟨l ++ [a, a + 5, a + 4, a + 3, a + 2, a + 1], ?_, ?_, ?_⟩
      · rw [Nat.mul_succ, ← List.range'_append_1, show 3 + 6 * m = a by omega,
          List.perm_iff_count]
        intro u
        simp only [List.count_append, hl.count_eq, List.count_cons, six,
          List.count_nil, Nat.zero_add]
        omega
      · rw [List.head?_append, hh]; rfl
      · rw [List.append_assoc, List.cons_append, List.isChain_split]
        refine ⟨hc, ?_⟩
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
          List.isChain_singleton, and_true, a, near, forward]
        omega
  obtain ⟨l, hl, hh, hc⟩ := before j
  obtain ⟨p, hp, ht⟩ := turn j (k - (j + 1))
  rw [Nat.add_sub_of_le hj] at ht
  let a := 6 * j + 3
  refine ⟨0 :: (l ++ [a, a + 5] ++ p ++ [a + 1, a + 2, a + 3, a + 4]), ?_, ?_, rfl, ?_⟩
  · rw [List.range_eq_range', show width k = (3 + 6 * j) + (6 + 6 * (k - (j + 1))) by
          unfold width; omega, ← List.range'_append_1, Nat.zero_add,
        ← List.range'_append_1 (s := 0) (m := 3), Nat.zero_add, Nat.add_comm 3 (6 * j),
        ← List.range'_append_1 (s := 6 * j + 3) (m := 6), List.perm_iff_count]
    intro u
    simp only [List.count_append, hl.count_eq, hp.count_eq, List.count_cons,
      show List.range' 0 3 = [0, 1, 2] from rfl, six, List.count_nil, Nat.zero_add,
      show 6 * (j + 1) + 3 = a + 6 by omega, ← show a = 6 * j + 3 from rfl]
    omega
  · rw [List.isChain_cons]
    refine ⟨?_, ?_⟩
    · simp [List.head?_append, hh, near, forward]
    · simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.isChain_split, List.isChain_cons_cons, List.isChain_cons_split]
      refine ⟨hc, ?_, ht, ?_⟩
      · exact .inl (.inr (.inr (.inr ⟨by omega, .inr (.inl ⟨by omega, rfl⟩)⟩)))
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> exact .inl (.inr (.inr (.inr ⟨by omega,
          .inl ⟨by omega, rfl⟩⟩)))
  · simp [List.getLast?_append, List.getLast?_cons, a, leaf]

end Selector

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
