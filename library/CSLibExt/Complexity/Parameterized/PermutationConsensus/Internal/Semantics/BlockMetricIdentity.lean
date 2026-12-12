/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricRealize

@[expose] public section

/-! # Block-interchange distance to the identity row

Christie's formula at the pinned model: a row `permWord p` is within `d` block interchanges of
the identity row exactly when the anchored cyclic successor of `p` differs from the reference
cycle by at most `2 * d` moves. One block interchange multiplies the successor by two
transpositions, which change the number of moves by at most two; conversely, a non-identity row
has an interchange whose two transpositions both split a cycle.
-/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

variable {n : ℕ}

lemma neighbors_blockInterchange_iff {x y : List ℕ} :
    y ∈ neighbors .blockInterchange x ↔ ∃ i j k l, i < j ∧ j ≤ k ∧ k < l ∧ l ≤ x.length ∧
      y = x.take i ++ (x.drop k).take (l - k) ++ (x.drop j).take (k - j) ++
        (x.drop i).take (j - i) ++ x.drop l := by
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
    List.mem_range'_1, List.pure_def, ↓reduceIte, List.mem_singleton]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, l, hl, rfl⟩
    exact ⟨i, j, k, l, by omega, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hl, rfl⟩
    exact ⟨i, by omega, j, by omega, k, by omega, l, by omega, rfl⟩

private lemma moveCount_conj {α : Type*} [Fintype α] (g σ : Perm α) :
    moveCount (g * σ * g⁻¹) = moveCount σ := by
  classical
  simp only [moveCount_eq_cycleType, cycleType_conj]

lemma successor_eq_mul (p : Perm (Fin n)) :
    successor p = anchored p * finRotate (n + 1) * (anchored p)⁻¹ := by
  ext x
  simp only [successor, permCongr_apply, Perm.mul_apply, Perm.inv_def]

/- The number of moves to the reference cycle is that of the breakpoint permutation. -/
lemma moveCount_successor_eq (p : Perm (Fin n)) :
    moveCount ((successor p)⁻¹ * referenceCycle n) =
      moveCount (breakpointPerm (anchored p)) := by
  rw [← moveCount_conj (anchored p) (breakpointPerm (anchored p)), successor_eq_mul]
  congr 1
  simp only [breakpointPerm, referenceCycle]
  group

/- After a block interchange the breakpoint permutation is multiplied by the two
transpositions of the anchored cut positions. -/
lemma moveCount_successor_blockPerm (p : Perm (Fin n)) {i j k l : Fin (n + 1)}
    (h : i < j ∧ j ≤ k ∧ k < l) :
    moveCount ((successor (p * blockPerm n i.val j.val k.val l.val
        ⟨h.1.le, h.2.1, h.2.2.le, Nat.lt_succ_iff.mp l.isLt⟩))⁻¹ * referenceCycle n) =
      moveCount (swap j l * (swap i k * breakpointPerm (anchored p))) := by
  have hsucc := successor_blockPerm (n := n) (i := i.val) (j := j.val) (k := k.val)
    (l := l.val) ⟨h.1, h.2.1, h.2.2, Nat.lt_succ_iff.mp l.isLt⟩
  simp only [Fin.eta] at hsucc
  set π := blockPerm n i.val j.val k.val l.val
    ⟨h.1.le, h.2.1, h.2.2.le, Nat.lt_succ_iff.mp l.isLt⟩
  have hconj : successor (p * π) = anchored p * successor π * (anchored p)⁻¹ := by
    rw [successor_eq_mul, successor_eq_mul π, anchored_mul, mul_inv_rev]
    group
  rw [← moveCount_conj (anchored p) (swap j l * (swap i k * breakpointPerm (anchored p))),
    hconj, hsucc]
  refine congrArg moveCount ?_
  simp only [breakpointPerm, referenceCycle, mul_inv_rev, inv_inv, swap_inv, mul_assoc,
    mul_inv_cancel, mul_one]

private lemma within_self (m : Move) (x : List ℕ) (d : ℕ) : within (.moves m) x x d = true := by
  cases d <;> simp [within]

private lemma within_succ_iff {m : Move} {x y : List ℕ} {d : ℕ} :
    within (.moves m) x y (d + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors m x, within (.moves m) z y d = true := by
  simp only [within, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]

lemma moveCount_successor_one (n : ℕ) :
    moveCount ((successor (1 : Perm (Fin n)))⁻¹ * referenceCycle n) = 0 := by
  rw [successor_one, inv_mul_cancel]
  simp [moveCount_eq_cycleType]

lemma anchored_ne_one {p : Perm (Fin n)} (hp : p ≠ 1) : anchored p ≠ 1 := by
  intro h
  apply hp
  apply Equiv.ext
  intro i
  have hi := congrArg (fun e : Perm (Fin (n + 1)) => e i.succ) h
  simp only [anchored_succ, Perm.one_apply] at hi
  simpa only [Perm.one_apply] using Fin.succ_inj.mp hi

/- Every block-interchange neighbor of a permutation row is a permutation row whose number of
moves to the reference cycle is at least two less. -/
lemma exists_permWord_of_mem_neighbors {p : Perm (Fin n)} {z : List ℕ}
    (hz : z ∈ neighbors .blockInterchange (permWord p)) :
    ∃ q : Perm (Fin n), z = permWord q ∧
      moveCount ((successor p)⁻¹ * referenceCycle n) ≤
        moveCount ((successor q)⁻¹ * referenceCycle n) + 2 := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, hl, rfl⟩ := neighbors_blockInterchange_iff.mp hz
  rw [length_permWord] at hl
  let I : Fin (n + 1) := ⟨i, by omega⟩
  let J : Fin (n + 1) := ⟨j, by omega⟩
  let K : Fin (n + 1) := ⟨k, by omega⟩
  let L : Fin (n + 1) := ⟨l, by omega⟩
  have h : I < J ∧ J ≤ K ∧ K < L := ⟨hij, hjk, hkl⟩
  refine ⟨p * blockPerm n i j k l ⟨hij.le, hjk, hkl.le, hl⟩, exchange_permWord p _, ?_⟩
  rw [moveCount_successor_eq, moveCount_successor_blockPerm p h]
  exact moveCount_le_swap_mul_swap_mul _ (ne_of_lt (h.1.trans_le h.2.1)) (ne_of_lt
    (h.2.1.trans_lt h.2.2))

/- A row other than the identity has a block-interchange neighbor with exactly two fewer moves
to the reference cycle. -/
lemma exists_neighbor_moveCount_add_two {p : Perm (Fin n)} (hp : p ≠ 1) :
    ∃ q : Perm (Fin n), permWord q ∈ neighbors .blockInterchange (permWord p) ∧
      moveCount ((successor q)⁻¹ * referenceCycle n) + 2 =
        moveCount ((successor p)⁻¹ * referenceCycle n) := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, h₁, h₂⟩ :=
    exists_breakpointPerm_split (anchored p) (anchored_zero p) (anchored_ne_one hp)
  have hl : l.val ≤ n := Nat.lt_succ_iff.mp l.isLt
  refine ⟨p * blockPerm n i.val j.val k.val l.val ⟨hij.le, hjk, hkl.le, hl⟩, ?_, ?_⟩
  · rw [← exchange_permWord]
    exact neighbors_blockInterchange_iff.mpr
      ⟨i.val, j.val, k.val, l.val, hij, hjk, hkl, by rw [length_permWord]; exact hl, rfl⟩
  · rw [moveCount_successor_blockPerm p ⟨hij, hjk, hkl⟩, moveCount_successor_eq]
    exact moveCount_swap_mul_swap_mul_add_two _ (ne_of_lt (hij.trans_le hjk))
      (ne_of_lt (hjk.trans_lt hkl)) h₁ h₂

/- **Christie's formula** for the distance to the identity row at the pinned model: within `d`
block interchanges exactly when the anchored cyclic successor is at most `2 * d` moves from the
reference cycle. -/
theorem within_blockInterchange_identity_iff (n d : ℕ) (p : Perm (Fin n)) :
    within (.moves .blockInterchange) (permWord p) (permWord (1 : Perm (Fin n))) d = true ↔
      moveCount ((successor p)⁻¹ * referenceCycle n) ≤ 2 * d := by
  constructor
  · intro h
    induction d generalizing p with
    | zero =>
      have hp : p = 1 := permWord_injective n (by simpa only [within, beq_iff_eq] using h)
      subst hp
      rw [moveCount_successor_one]
    | succ d ih =>
      rcases within_succ_iff.mp h with he | ⟨z, hz, hz'⟩
      · have hp : p = 1 := permWord_injective n he
        subst hp
        rw [moveCount_successor_one]
        omega
      · obtain ⟨q, rfl, hq⟩ := exists_permWord_of_mem_neighbors hz
        have := ih q hz'
        omega
  · intro h
    induction d generalizing p with
    | zero =>
      by_cases hp : p = 1
      · subst hp
        exact within_self _ _ 0
      · obtain ⟨q, -, hq⟩ := exists_neighbor_moveCount_add_two hp
        omega
    | succ d ih =>
      by_cases hp : p = 1
      · subst hp
        exact within_self _ _ _
      · obtain ⟨q, hq, hc⟩ := exists_neighbor_moveCount_add_two hp
        exact within_succ_iff.mpr (Or.inr ⟨permWord q, hq, ih q (by omega)⟩)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
