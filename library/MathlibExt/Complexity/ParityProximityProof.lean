/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace MathlibExt.Complexity.ParityProximity

open Finset
open scoped BigOperators

/-- **A three-query proximity proof for odd parity.** For an input of $n+1$ bits, supply $n$
intermediate parity bits between fixed endpoints zero and one. Check one of the $n+1$ successive
parity updates uniformly, reading one input bit and at most two proof bits. An odd input admits
a proof passing every check. On an even input every proof fails at least one check, so rejection
probability is at least $1/(n+1)$. The construction includes a one-bit input and empty proof.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.2, Example 7.15, p. 180, gives a three-query odd-parity proof using
partial sums and a separate final parity check. The fixed-endpoint variant, including a
one-bit word with no proof bits, is proved here. -/
theorem oddParity_proximity_test {n : ℕ} (w : Fin (n + 1) → ZMod 2) :
    let passes := fun (a : Fin n → ZMod 2) (i : Fin (n + 1)) =>
      Fin.snoc (α := fun _ => ZMod 2) a 1 i = Fin.cons (α := fun _ => ZMod 2) 0 a i + w i
    ((∑ i, w i) = 1 → ∃ a, ∀ i, passes a i) ∧
    ((∑ i, w i) ≠ 1 → ∀ a, 1 ≤ (univ.filter fun i => ¬passes a i).card) := by
  classical
  intro passes
  constructor
  · intro odd
    let acc (j : ℕ) := ∑ i, if i.val < j then w i else 0
    let a (i : Fin n) := acc (i.val + 1)
    have before (i : Fin (n+1)) : Fin.cons (α := fun _ => ZMod 2) 0 a i = acc i.val := by
      induction i using Fin.cases with
      | zero => simp [acc]
      | succ i => simp [a]
    have after (i : Fin (n+1)) : Fin.snoc (α := fun _ => ZMod 2) a 1 i = acc (i.val+1) := by
      induction i using Fin.lastCases with
      | last =>
        have le (j : Fin (n+1)) : j.val ≤ n := by omega
        simpa [acc, le] using odd.symm
      | cast i => simp [a]
    refine ⟨a, fun i => ?_⟩
    change Fin.snoc (α := fun _ => ZMod 2) a 1 i = Fin.cons (α := fun _ => ZMod 2) 0 a i + w i
    rw [after, before]
    have partition (j : Fin (n+1)) :
        (if j.val < i.val + 1 then w j else 0) =
          (if j.val < i.val then w j else 0) + (if j = i then w j else 0) := by
      by_cases e : j = i
      · subst j; simp
      · have h : j.val ≠ i.val := fun h => e (Fin.ext h)
        have iff : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp [e, iff]
    simp only [acc, partition, sum_add_distrib]; simp
  · intro even a
    by_contra! h
    have none : (univ.filter fun i => ¬passes a i) = ∅ := card_eq_zero.mp (by omega)
    have all (i) : passes a i := by
      by_contra no
      have hi : i ∈ univ.filter (fun j => ¬passes a j) := mem_filter.mpr ⟨mem_univ i, no⟩
      exact notMem_empty i (none ▸ hi)
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => all i)
    change (∑ i, Fin.snoc (α := fun _ => ZMod 2) a 1 i) =
      ∑ i, (Fin.cons (α := fun _ => ZMod 2) 0 a i + w i) at eq
    rw [sum_add_distrib] at eq
    have l : (∑ i, Fin.snoc (α := fun _ => ZMod 2) a 1 i) = (∑ j, a j) + 1 := by
      rw [Fin.sum_univ_castSucc]; simp
    have r : (∑ i, Fin.cons (α := fun _ => ZMod 2) 0 a i) = ∑ j, a j := by
      rw [Fin.sum_univ_succ]; simp
    rw [l, r] at eq
    exact even (add_left_cancel eq).symm

end MathlibExt.Complexity.ParityProximity
