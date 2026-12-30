/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Reconstructing two hidden lookup orders from simultaneous discoveries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket lookups, pp. 66–67. Vadhan discusses static hash buckets. The parallel
discovery calendar and its exact multiplicity of ordered scan pairs are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ParallelBucketFirstReadProfiles
open Finset

/-- **Labeled scan-pair count for a simultaneous first-discovery calendar.** At tick
$k$ label the newly discovered keys canonically by $2k$ and, if needed, $2k+1$. The
backlogs $A,B$ contain keys not yet read by the first and second copies respectively
but already seen by the other. A complete run must exhaust both backlogs. A tick with
no discoveries takes one old key from each backlog. With one new key, both can read it,
or one can read it while the other removes an old key. With two new keys their order
is free. More than two discoveries in one tick is impossible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket lookups, pp. 66–67. Vadhan describes static lookup in hash buckets. The
parallel two-copy experiment and its labeled history count are defined here. -/
def histories : List ℕ → ℕ → Finset ℕ → Finset ℕ → ℕ
  | [],_,A,B => if A=∅ ∧ B=∅ then 1 else 0
  | 0::L,k,A,B => ∑ i ∈ A,∑ j ∈ B,histories L (k+1) (A.erase i) (B.erase j)
  | 1::L,k,A,B => histories L (k+1) A B+
      (∑ i ∈ A,histories L (k+1) (insert (2*k) (A.erase i)) B)+
      (∑ j ∈ B,histories L (k+1) A (insert (2*k) (B.erase j)))
  | 2::L,k,A,B => histories L (k+1) (insert (2*k) A) (insert (2*k+1) B)+
      histories L (k+1) (insert (2*k+1) A) (insert (2*k) B)
  | (_+3)::_,_,_,_ => 0

/-- **Multiplicative count from two backlog sizes.** Distinct old keys give independent
choices on a zero-discovery tick, one discovery has a simultaneous-read option and two
one-sided options, and two discoveries have two orientations. Each copy reads exactly
one key per tick. The two sizes may be unequal after an externally supplied prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket lookups, pp. 66–67. Vadhan considers probe costs within a bucket. The
size-only count for parallel first-read times is defined here. -/
def ways : List ℕ → ℕ → ℕ → ℕ
  | [],a,b => if a=0 ∧ b=0 then 1 else 0
  | 0::L,a,b => a*b*ways L (a-1) (b-1)
  | 1::L,a,b => (1+a+b)*ways L a b
  | 2::L,a,b => 2*ways L (a+1) (b+1)
  | (_+3)::_,_,_ => 0

/-- **Each labeled first-discovery calendar is counted by one scalar backlog.**
With arbitrary finite initial backlogs of labels below the new-label range the recursion
on sizes exactly counts the labeled histories. For the two-copy lookup started empty,
a one-discovery tick leaves the backlog size unchanged in *each* copy: a newly discovered
key enters the backlog of the copy that did not read it while that same copy consumes
one old key. Thus on equal backlogs the factor is one plus twice the backlog size. The
other factors are its square for zero discoveries and two for a double discovery. Empty
final backlogs are required; a zero product certifies an impossible complete calendar.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket lookups, pp. 66–67. Vadhan treats static lookup in hash buckets. The
two-hidden-order discovery count and the scalar reduction are proved here. -/
theorem calendar :
    (∀ (L : List ℕ) k (A B : Finset ℕ),(∀ i∈A,i<2*k) → (∀ i∈B,i<2*k) →
      histories L k A B=ways L A.card B.card) ∧
    (∀ (L : List ℕ) d,ways (1::L) d d=(1+2*d)*ways L d d) := by
  constructor
  · intro L; induction L with
    | nil => intro k A B _ _; simp [histories,ways]
    | cons t L ih =>
      intro k A B ha hb
      have later (U : Finset ℕ) (old : ∀ i∈U,i<2*k) : ∀ i∈U,i<2*(k+1) := by
        intro i hi; have := old i hi; omega
      have remove (U : Finset ℕ) (old : ∀ i∈U,i<2*k) j : ∀ i∈U.erase j,i<2*(k+1) :=
        fun i hi ↦ later _ old i (mem_erase.mp hi).2
      have add (U : Finset ℕ) (old : ∀ i∈U,i<2*k) u (lo : 2*k ≤ u) (hi : u < 2*(k+1)) :
          (insert u U).card=U.card+1 ∧ ∀ i∈insert u U,i<2*(k+1) := by
        refine ⟨card_insert_of_notMem (fun h ↦ (old u h).not_ge lo),?_⟩
        intro i h; rcases mem_insert.mp h with rfl|o; · exact hi
        exact later _ old i o
      obtain ⟨a0,ha0⟩ := add _ ha (2*k) le_rfl (by omega)
      obtain ⟨b0,hb0⟩ := add _ hb (2*k) le_rfl (by omega)
      obtain ⟨a1,ha1⟩ := add _ ha (2*k+1) (by omega) (by omega)
      obtain ⟨b1,hb1⟩ := add _ hb (2*k+1) (by omega) (by omega)
      cases t with
      | zero =>
        simp only [histories,ways]; rw [Nat.mul_assoc]; apply sum_const_nat; intro i hi
        apply sum_const_nat; intro j hj
        rw [ih _ _ _ (remove _ ha _) (remove _ hb _),card_erase_of_mem hi,card_erase_of_mem hj]
      | succ t =>
        cases t with
        | zero =>
          have swap (U : Finset ℕ) (old : ∀ i∈U,i<2*k) (j : ℕ) (mem : j∈U) :
              (insert (2*k) (U.erase j)).card=U.card ∧
                ∀ i∈insert (2*k) (U.erase j),i<2*(k+1) := by
            have pr : ∀ i∈U.erase j,i<2*k := fun i hi ↦ old i (mem_erase.mp hi).2
            obtain ⟨h₁,h₂⟩ := add _ pr (2*k) le_rfl (by omega)
            rw [card_erase_of_mem mem] at h₁; have p := card_pos.mpr ⟨j,mem⟩
            exact ⟨by omega,h₂⟩
          have left : (∑ i ∈ A,histories L (k+1) (insert (2*k) (A.erase i)) B)=
              A.card*ways L A.card B.card := by
            apply sum_const_nat; intro i hi; obtain ⟨sz,fr⟩ := swap A ha i hi
            rw [ih _ _ _ fr (later B hb),sz]
          have right : (∑ j ∈ B,histories L (k+1) A (insert (2*k) (B.erase j)))=
              B.card*ways L A.card B.card := by
            apply sum_const_nat; intro j hj; obtain ⟨sz,fr⟩ := swap B hb j hj
            rw [ih _ _ _ (later A ha) fr,sz]
          simp only [histories,ways,ih _ _ _ (later A ha) (later B hb),left,right]; ring
        | succ t =>
          cases t with
          | zero => simp [histories,ways,ih _ _ _ ha0 hb1,ih _ _ _ ha1 hb0,a0,b0,a1,b1]; omega
          | succ => rfl
  · intro L d; simp only [ways]; ring

end MathlibExt.Combinatorics.ParallelBucketFirstReadProfiles
