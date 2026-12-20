/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Simultaneous optima when merging two bucket banks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hash storage, pp. 66–67. Vadhan studies hashing
collisions for distinct keys. The collision part is the rearrangement inequality and its equality
case (see `simultaneous`); the peak-load comparison is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedBankMergeOptima
open Finset

/-- **Pairs of formerly separated keys that collide after merging.** Each original
bucket is kept intact. When a bucket of load $a$ meets one of load $b$, exactly $ab$ new
unordered pairs collide, one key from each bank. Old collisions are not charged again.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hash storage, pp. 66–67. Vadhan considers key
pairs sent to the same address. This deterministic cost compares bijective coalescings of two
supplied banks rather than choosing a random hash function. -/
def added {n : ℕ} (a b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) := ∑ i,a i*b (σ i)

/-- **One arrangement minimizes both pair collisions and peak occupancy.** In two
finite equally sized banks, arrange the first loads in increasing order and the second in
decreasing order. Pairing them in this order minimizes the sum of cross-bank collision
counts. A competing layout ties on that objective exactly when no strictly larger first
load meets a strictly larger second load. Independently, any capacity met by every bucket
of a competing layout is met by the opposite-order pairing too. Thus no tradeoff between
the best achievable peak and the best collision total is required.

Source: the first two conjuncts are the rearrangement inequality and its equality case, as in
Mathlib's `Mathlib/Algebra/Order/Rearrangement.lean` (`Antivary.sum_mul_le_sum_mul_comp_perm`
and `Antivary.sum_mul_eq_sum_mul_comp_perm_iff`); see G. H. Hardy, J. E. Littlewood and
G. Pólya, *Inequalities*, Cambridge University Press, 1934, Theorem 368 (not read; unverified).
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static hash storage, pp. 66–67, motivates counting
colliding key pairs but does not contain these statements. The peak-load clauses are derived
here. These statements compare deterministic bank mergers without moving individual keys between
buckets inside either bank. -/
theorem simultaneous {n : ℕ} (a b : Fin n → ℕ) (up : Monotone a) (down : Antitone b)
    (σ : Equiv.Perm (Fin n)) :
    added a b (Equiv.refl _) ≤ added a b σ ∧
      (added a b σ=added a b (Equiv.refl _) ↔ Antivary a (b ∘ σ)) ∧
      (∀ i,∃ j,a i+b i ≤ a j+b (σ j)) ∧
      (∀ cap,(∀ i,a i+b i ≤ cap) ↔ ∃ τ : Equiv.Perm (Fin n),∀ i,a i+b (τ i) ≤ cap) := by
  classical
  have witness (τ : Equiv.Perm (Fin n)) (i : Fin n) : ∃ j,i ≤ j ∧ τ j ≤ i := by
    by_contra! no
    let S := univ.filter (fun j : Fin n ↦ i ≤ j)
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have sub : S.image τ ⊆ S.erase i := by
      intro j hj; obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      have gt := no v (mem_filter.mp hv).2
      exact mem_erase.mpr ⟨gt.ne',mem_filter.mpr ⟨mem_univ _,gt.le⟩⟩
    have card := card_le_card sub
    rw [card_image_of_injective _ τ.injective,card_erase_of_mem hi] at card
    have nz := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩); omega
  have dominate (τ : Equiv.Perm (Fin n)) (i : Fin n) : ∃ j,a i+b i ≤ a j+b (τ j) := by
    obtain ⟨j,l,r⟩ := witness τ i; exact ⟨j,Nat.add_le_add (up l) (down r)⟩
  refine ⟨(up.antivary down).sum_mul_le_sum_mul_comp_perm,
    (up.antivary down).sum_mul_eq_sum_mul_comp_perm_iff,dominate σ,?_⟩
  intro cap; constructor
  · intro h; exact ⟨Equiv.refl _,h⟩
  · rintro ⟨τ,h⟩ i; obtain ⟨j,le⟩ := dominate τ i; exact le.trans (h j)

end MathlibExt.Combinatorics.PairedBankMergeOptima
