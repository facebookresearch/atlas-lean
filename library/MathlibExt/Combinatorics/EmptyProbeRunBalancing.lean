/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Run-length tails for unsuccessful forward probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan avoids collisions in a static table. The
deterministic layout optimization here is for forward probing up to the first empty slot; there is
no randomness assumption on the layout.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.EmptyProbeRunBalancing
open Finset
variable {I : Type*} [Fintype I]

/-- **Number of unsuccessful starts surviving a time threshold.** Partition a circular
linear-probe table at its empty buckets. For an empty bucket following $r$ occupied slots,
there is one possible initial position for each distance $0,\ldots,r$ to that empty bucket.
Counting the final empty probe, more than $k+1$ probes are needed from exactly $(r-k)_+$ of
these positions. Sum over the empty-bucket blocks; a uniform start divides by table size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. Vadhan discusses finite hash lookups. The run
partition models forward probes in a fixed nonfull table rather than a collision-free assignment.
-/
def tail (r : I → ℕ) (k : ℕ) := ∑ i,(r i-k)

/-- **All tails of a balanced run layout are minimal.** For a fixed number of runs and
a fixed occupied count $mq+s$, $0\le s<m$, suppose run lengths are all $q$ or $q+1$. For
every threshold at once this layout attains the minimum possible number of starts requiring
more than $k+1$ probes. Conversely, matching these minima at just thresholds $q$ and $q+1$
already forces every run length into that adjacent pair. Bunching all occupied slots before
one empty bucket simultaneously maximizes the tails. No input hash distribution is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67. The source estimates collisions for a random
dictionary. This extremal theorem treats actual circular layouts and all unsuccessful-search
cutoffs. -/
theorem extremes (r b : I → ℕ) (q : ℕ) (eq : (∑ i, r i) = ∑ i, b i)
    (balance : ∀ i, b i = q ∨ b i = q + 1) :
    (∀ k,tail b k ≤ tail r k ∧ tail r k ≤ (∑ i,r i)-k) ∧
      ((tail r q=tail b q ∧ tail r (q+1)=tail b (q+1)) ↔ ∀ i,r i=q ∨ r i=q+1) := by
  have split (f : I → ℕ) k : tail f k + (∑ i,min (f i) k)=∑ i,f i := by
    unfold tail; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; omega
  have high (f : I → ℕ) k : tail f k ≤ (∑ i,f i)-k := by
    by_cases hit : ∃ i,k ≤ f i
    · obtain ⟨i,h⟩ := hit
      have le : k ≤ ∑ j,min (f j) k := by simpa [min_eq_right h] using
        (single_le_sum (s := univ) (f := fun j ↦ min (f j) k) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ i))
      have id := split f k; omega
    · push Not at hit; have z : tail f k=0 := sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hit i).le
      omega
  have best (f : I → ℕ) (balanced : ∀ i,f i=q ∨ f i=q+1) (k : ℕ) :
      tail f k=(∑ i,f i)-min ((∑ i,f i)) (Fintype.card I*k) := by
    by_cases h : k ≤ q
    · have same : (∑ i,min (f i) k)=Fintype.card I*k := by
        simp_rw [show ∀ i,min (f i) k=k by intro i; rcases balanced i with z|z <;> omega]; simp
      have id := split f k; omega
    · have z : tail f k=0 := sum_eq_zero fun i _ ↦
        Nat.sub_eq_zero_of_le (by rcases balanced i with z|z <;> omega)
      have le : (∑ i,f i) ≤ Fintype.card I*k := by
        calc _ ≤ ∑ _i : I,k := sum_le_sum fun i _ ↦ by rcases balanced i with z|z <;> omega
             _ = _ := by simp
      omega
  constructor
  · intro k; refine ⟨?_,high r k⟩; rw [best b balance,← eq]
    have capped : (∑ i,min (r i) k) ≤ Fintype.card I*k := by
      simpa using sum_le_sum (s := univ) (fun i _ ↦ min_le_right (r i) k)
    have id := split r k; omega
  · constructor
    · rintro ⟨e,z⟩ i
      have bz : tail b (q+1)=0 := sum_eq_zero fun i _ ↦
        Nat.sub_eq_zero_of_le (by rcases balance i with h|h <;> omega)
      have hi := (sum_eq_zero_iff.mp (z.trans bz)) i (mem_univ i)
      have be : (∑ j,min (b j) q)=Fintype.card I*q := by
        simp_rw [show ∀ j,min (b j) q=q by intro j; rcases balance j with h|h <;> omega]; simp
      have sat : (∑ j,(q-min (r j) q))=0 := by
        have sr := split r q; have sb := split b q
        have id : (∑ j,(q-min (r j) q))+(∑ j,min (r j) q)=Fintype.card I*q := by
          rw [← sum_add_distrib]; simp_rw [Nat.sub_add_cancel (min_le_right _ _)]; simp
        omega
      have lo := (sum_eq_zero_iff.mp sat) i (mem_univ i); omega
    · intro h; rw [best r h,best r h,best b balance,best b balance,eq]; exact ⟨rfl,rfl⟩

end MathlibExt.Combinatorics.EmptyProbeRunBalancing
