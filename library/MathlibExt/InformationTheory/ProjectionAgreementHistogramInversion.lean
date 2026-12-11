/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Recovering distance profiles from coordinate hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §5.1.1, Definition 5.2, p. 133. Vadhan defines hash families and
relative Hamming agreement. The projection transform and exact histogram identification are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ProjectionAgreementHistogramInversion
open Finset
variable {I A R : Type*} [Fintype I] [Fintype R] [DecidableEq A]

/-- **Coordinate agreements.** Record the finite set of positions where a supplied pair
of words has the same symbol. Its cardinality is the word length minus their raw Hamming
distance. Pair labels can have arbitrary multiplicity in the dataset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §5.1.1, Definition 5.2, p. 133. Vadhan defines relative Hamming
agreement. This set records the exact unnormalized agreement positions. -/
def agree (x y : R → I → A) (r : R) := univ.filter (fun i ↦ x r i=y r i)

/-- **Collision total across projection hashes.** For each weighted word pair, count
all size-$k$ coordinate subsets on which its projections agree. The weight is a natural
multiplicity, so no division by the number of pairs or projections is implicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §5.1.1, Definition 5.2, p. 133. The source defines a hash family
and individual word agreement. This aggregate invariant for coordinate hashes is local. -/
def collisions [DecidableEq I] (x y : R → I → A) (w : R → ℕ) (k : ℕ) :=
  ∑ r, w r * #((univ.powersetCard k).filter (fun T : Finset I ↦ T ⊆ agree x y r))

/-- **The full projection spectrum determines the histogram.** On finitely many labeled
pairs of equal-length words over any alphabet with decidable equality, size-$k$ collision
counts equal a binomial sum of agreement multiplicities. Conversely these counts at every
size from zero to word length uniquely determine all the multiplicities: descend from the
largest agreement class, whose diagonal coefficient is one. This recovers a distance
histogram but does not identify which pair has a given distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §5.1.1, Definition 5.2, p. 133. Vadhan introduces Hamming
agreement and hash collisions. The inversion across a complete sequence of coordinate projection
sizes is derived here. -/
theorem identify [DecidableEq I] (x y : R → I → A) (w : R → ℕ) :
    let N := Fintype.card I
    let H := fun j : Fin (N + 1) ↦ ∑ r with (agree x y r).card=j.val,w r
    (∀ k, collisions x y w k=∑ j : Fin (N + 1),H j*j.val.choose k) ∧
      ∀ h : Fin (N + 1) → ℕ,
        (∀ k : Fin (N + 1), collisions x y w k.val=∑ j,h j*j.val.choose k.val) →
        h=H := by
  classical
  intro N H
  let idx : R → Fin (N + 1) := fun r ↦ ⟨(agree x y r).card,by
    have := card_le_univ (agree x y r); dsimp [N]; omega⟩
  have form k : collisions x y w k=∑ j : Fin (N + 1),H j*j.val.choose k := by
    have eq (r : R) : (univ.powersetCard k).filter (fun T : Finset I ↦ T ⊆ agree x y r) =
        (agree x y r).powersetCard k := by ext T; simp [and_comm]
    unfold collisions; simp_rw [eq,card_powersetCard]; rw [← sum_fiberwise univ idx]
    apply sum_congr rfl; intro j _; dsimp only [H]; rw [sum_mul]
    have sets : univ.filter (fun r ↦ idx r=j) = univ.filter (fun r ↦ (agree x y r).card=j.val) := by
      ext r; simp [idx,Fin.ext_iff]
    rw [sets]; apply sum_congr rfl; intro r hr; rw [(mem_filter.mp hr).2]
  refine ⟨form,?_⟩; intro h cert; funext j
  have desc (d : ℕ) (k : Fin (N + 1)) (hk : N-k.val=d) : h k=H k := by
    induction d using Nat.strong_induction_on generalizing k with
    | ind d ih =>
      have z := cert k; rw [form] at z
      have same : (∑ i ∈ univ.erase k, h i*i.val.choose k.val) =
          ∑ i ∈ univ.erase k,H i*i.val.choose k.val := by
        apply sum_congr rfl; intro i hi; have ne := ne_of_mem_erase hi
        rcases lt_or_gt_of_ne ne with l|l
        · simp [Nat.choose_eq_zero_of_lt (show i.val < k.val from l)]
        · rw [ih (N-i.val) (by have := i.isLt; change k.val < i.val at l; omega) i rfl]
      rw [← sum_erase_add univ _ (mem_univ k),
        ← sum_erase_add univ (fun i ↦ h i*i.val.choose k.val) (mem_univ k)] at z
      simp only [Nat.choose_self,mul_one] at z; omega
  exact desc _ j rfl

end MathlibExt.InformationTheory.ProjectionAgreementHistogramInversion
