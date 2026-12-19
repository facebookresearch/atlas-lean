/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum

/-! # Checks for the residue-class count in n-color partitions -/

namespace MetaMathlibExt

open Finset

-- At size 2, only the two copies of 1 in 1+1 contribute to the residue-1 count.
example :
    ∑ s ∈ nColorPartitions 2, (s.filter fun p => p.1 % 3 = 1).card =
      ∑ j ∈ Icc 1 2, (∑ d ∈ j.divisors.filter (fun d => d % 3 = 1), d) *
        (nColorPartitions (2 - j)).card := calc
  _ = 2 := by rw [nColorPartitions_card_small.2.2.2.2]; decide +kernel
  _ = _ := by
    symm
    rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide +kernel,
      sum_insert (by decide), sum_singleton]
    simp only [Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1]
    decide +kernel

-- At size 2, the two colors of 2 each contribute one part to the residue-2 count.
example :
    ∑ s ∈ nColorPartitions 2, (s.filter fun p => p.1 % 3 = 2).card =
      ∑ j ∈ Icc 1 2, (∑ d ∈ j.divisors.filter (fun d => d % 3 = 2), d) *
        (nColorPartitions (2 - j)).card := calc
  _ = 2 := by rw [nColorPartitions_card_small.2.2.2.2]; decide +kernel
  _ = _ := by
    symm
    rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide +kernel,
      sum_insert (by decide), sum_singleton]
    simp only [Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1]
    decide +kernel

-- The contributing size-4 partitions are exactly a colored 2 joined to a size-2 partition.
private theorem residueTwoCount_four :
    (∑ s ∈ nColorPartitions 4, (s.filter fun p => p.1 % 3 = 2).card) = 8 := by
  let contributing : Finset (Multiset (ℕ × ℕ)) :=
    {{(2, 1), (1, 1), (1, 1)}, {(2, 2), (1, 1), (1, 1)},
      {(2, 1), (2, 1)}, {(2, 1), (2, 2)}, {(2, 2), (2, 2)}}
  have hsubset : contributing ⊆ nColorPartitions 4 := by
    intro s hs
    simp only [contributing, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rw [mem_nColorPartitions] <;> decide +kernel
  calc
    _ = ∑ s ∈ contributing, (s.filter fun p => p.1 % 3 = 2).card := by
      symm
      refine sum_subset hsubset fun s hs hnot => ?_
      rw [Multiset.filter_eq_nil.2]
      · rfl
      intro p hp hresidue
      obtain ⟨hcolor, hsize⟩ := (mem_nColorPartitions 4 s).mp hs
      have hle : p.1 ≤ 4 := hsize ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
      have hpart : p.1 = 2 := by omega
      have hc := hcolor p hp
      have hcolor' : p = (2, 1) ∨ p = (2, 2) := by
        rcases p with ⟨d, c⟩
        simp only [Prod.mk.injEq]
        omega
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
      have ht : t ∈ nColorPartitions 2 := by
        refine (mem_nColorPartitions 2 t).mpr ⟨fun x hx => hcolor x (Multiset.mem_cons_of_mem hx), ?_⟩
        simp only [Multiset.map_cons, Multiset.sum_cons, hpart] at hsize
        omega
      rw [nColorPartitions_card_small.2.2.2.2] at ht
      simp only [mem_insert, mem_singleton] at ht
      apply hnot
      rcases hcolor' with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide +kernel
    _ = 8 := by decide +kernel

-- On the divisor side, only j = 2 and j = 4 contribute: 2 * C(2) + 2 * C(0) = 8.
example :
    ∑ s ∈ nColorPartitions 4, (s.filter fun p => p.1 % 3 = 2).card =
      ∑ j ∈ Icc 1 4, (∑ d ∈ j.divisors.filter (fun d => d % 3 = 2), d) *
        (nColorPartitions (4 - j)).card := calc
  _ = 8 := residueTwoCount_four
  _ = _ := by
    symm
    rw [show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide +kernel,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [Nat.reduceSub, nColorPartitions_card_small.1, nColorPartitions_card_small.2.1,
      nColorPartitions_card_small.2.2.1, nColorPartitions_card_small.2.2.2.1]
    decide +kernel

-- Check that clients can apply the public residue-class theorem.
example (m r k : ℕ) (hm : 1 ≤ m) (hk : 0 < k) (hkr : k < r) :
    ∑ s ∈ nColorPartitions m, (s.filter fun p => p.1 % r = k).card =
      ∑ j ∈ Icc 1 m, (∑ d ∈ j.divisors.filter (fun d => d % r = k), d) *
        (nColorPartitions (m - j)).card :=
  nColor_partsModEq_eq_sum m r k hm hk hkr

-- The original specialization still exposes the even-divisor weight.
example (m : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ nColorPartitions m, (s.filter fun p => Even p.1).card =
      ∑ j ∈ Icc 1 m, sigmaEven j * (nColorPartitions (m - j)).card :=
  nColor_evenParts_eq_sum_sigmaEven m hm

end MetaMathlibExt
