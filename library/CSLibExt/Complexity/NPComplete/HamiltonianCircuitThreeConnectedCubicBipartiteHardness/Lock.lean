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
# A three-terminal fragment with a mandatory terminal

Delete vertex zero from a 34-cycle with an odd-even perfect matching. The remaining
terminals are 1, 9 and 33. To exclude a spanning path from 1 to 9 we keep the unused
vertices as a bit mask. After a proper prefix, each unused vertex other than the next
vertex and the final vertex must still have two distinct neighbors in the suffix.
Only neighbors of the vertex just removed need to be tested for this obstruction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Fragment

/-- Neighbors after removing vertex zero. Vertex labels are 1 through 33. -/
@[expose] public def neighbors (v : ℕ) : List ℕ :=
  [[], [2, 6], [1, 3, 17], [2, 4, 8], [3, 5, 13], [4, 6, 12], [5, 7, 1], [6, 8, 16],
    [7, 9, 3], [8, 10], [9, 11, 15], [10, 12, 28], [11, 13, 5], [12, 14, 4], [13, 15, 21],
    [14, 16, 10], [15, 17, 7], [16, 18, 2], [17, 19, 23], [18, 20, 26], [19, 21, 31],
    [20, 22, 14], [21, 23, 29], [22, 24, 18], [23, 25, 33], [24, 26, 30], [25, 27, 19],
    [26, 28, 32], [27, 29, 11], [28, 30, 22], [29, 31, 25], [30, 32, 20], [31, 33, 27],
    [32, 24]].getD v []

/-- Adjacent labels occur in one another's lists. -/
@[expose] public def Step (u v : ℕ) : Prop := v ∈ neighbors u ∧ u ∈ neighbors v

private def two (mask v : ℕ) : Bool :=
  (neighbors v).any fun i => mask.testBit i && (neighbors v).any fun j =>
    i != j && mask.testBit j

private def viable (mask a b : ℕ) : Bool :=
  (neighbors a).all fun v => v == b || v == 9 || !mask.testBit v || two mask v

private def trace : ℕ → ℕ → ℕ → Bool
  | 0, _, a => a == 9
  | n + 1, mask, a =>
    a != 9 && (neighbors a).any fun b =>
      mask.testBit b && viable mask a b && trace n (mask ^^^ 2 ^ b) b

private theorem interior {a v : ℕ} {l : List ℕ} (hd : (a :: l).Nodup)
    (hc : (a :: l).IsChain Step) (he : (a :: l).getLast? = some 9)
    (hv : v ∈ a :: l) (ha : v ≠ a) (ht : v ≠ 9) :
    ∃ i ∈ neighbors v, i ∈ a :: l ∧ ∃ j ∈ neighbors v, i ≠ j ∧ j ∈ a :: l := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp hv).resolve_left ha)
  cases q with
  | nil =>
    rw [← List.cons_append, List.getLast?_concat, Option.some.injEq] at he
    exact (ht he).elim
  | cons j q =>
    rw [← List.cons_append] at hd hc ⊢
    have hi := List.getLast_mem (l := a :: p) (by simp)
    have hj : j ∈ v :: j :: q := by simp
    exact ⟨_, (hc.rel_getLast_head_of_append (by simp) (by simp)).2,
      List.mem_append_left _ hi, j, hc.right_of_append.rel.1,
      (List.nodup_append.mp hd).2.2 _ hi _ hj, List.mem_append_right _ hj⟩

private theorem trace_of_suffix {a mask : ℕ} {l : List ℕ} (hd : (a :: l).Nodup)
    (hc : (a :: l).IsChain Step) (he : (a :: l).getLast? = some 9)
    (hm : ∀ v, mask.testBit v = true ↔ v ∈ l) : trace l.length mask a = true := by
  induction l generalizing a mask with
  | nil => simpa [trace] using he
  | cons b l ih =>
    rw [List.getLast?_cons_cons] at he
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hab, hc⟩ := List.isChain_cons_cons.mp hc
    have ha9 : a ≠ 9 := by
      rintro rfl
      obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp he
      exact ha (by rw [hp]; simp)
    rw [List.length_cons, trace, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
    refine ⟨ha9, b, hab.1, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨(hm b).mpr (by simp), ?_⟩, ih hd hc he ?_⟩
    · apply List.all_eq_true.mpr
      intro v _
      by_cases hb : v = b
      · simp [hb]
      by_cases ht : v = 9
      · simp [ht]
      by_cases hv : mask.testBit v = true
      · obtain ⟨i, hi, him, j, hj, hne, hjm⟩ := interior hd hc he ((hm v).mp hv) hb ht
        have htwo : two mask v = true := by
          simp only [two, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
          exact ⟨i, hi, (hm i).mpr him, j, hj, hne, (hm j).mpr hjm⟩
        simp [htwo]
      · simp [hv]
    · intro v
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases h : b = v
      · subst v
        have hb := (hm b).mpr (by simp)
        simp [hb, (List.nodup_cons.mp hd).1]
      · simp [h, hm, Ne.symm h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The kernel checks all viable prefixes starting at 1, with bits 2 through 33 remaining.
private theorem no_trace : trace 32 17179869180 1 = false := by
  decide +kernel

/-- A simple path listing the 33 labels from 1 to 9 cannot follow the fragment edges. -/
public theorem no_path {l : List ℕ} (hd : l.Nodup) (hc : l.IsChain Step)
    (hm : ∀ v, v ∈ l ↔ 1 ≤ v ∧ v ≤ 33) (hs : l.head? = some 1)
    (he : l.getLast? = some 9) : False := by
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hs
  have mem (v : ℕ) : v ∈ p ↔ 2 ≤ v ∧ v < 34 := by
    by_cases h : v = 1
    · subst v
      simp [(List.nodup_cons.mp hd).1]
    · specialize hm v
      simp only [List.mem_cons, h, false_or] at hm
      rw [hm]
      omega
  have hp : p.Perm (List.range' 2 32) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp hd).2 (List.nodup_range' _)).mpr
    intro v
    simp only [mem, List.mem_range', Nat.one_mul]
    exact ⟨fun h => ⟨v - 2, by omega, by omega⟩, by rintro ⟨i, hi, rfl⟩; omega⟩
  have mask (v : ℕ) : Nat.testBit 17179869180 v = true ↔ v ∈ p := by
    change Nat.testBit ((2 ^ 34 - 1) ^^^ (2 ^ 2 - 1)) v = true ↔ _
    rw [mem, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases h : v < 2
    · simp [h, show v < 34 by omega, not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]
  have h := trace_of_suffix hd hc he mask
  rw [hp.length_eq, List.length_range', no_trace] at h
  contradiction

end Fragment

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
