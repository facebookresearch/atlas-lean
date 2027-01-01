/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Robust representatives of neighborhood families

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan defines vertex expansion using neighborhood
sizes. Erasure thresholds, weighted failure costs and Hall obstructions are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.NeighborReserveCertificates
open Finset
variable {L R : Type*} [DecidableEq R]

/-- **Distinct surviving representatives.** Each request must receive one of its listed
neighbors, no two requests may use the same site, and no assigned site may lie among the
given erasures. Neighborhoods are finite even if the ambient types are not.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Definition 4.3 counts distinct right neighbors. This
assignment requirement is imposed here. -/
def Routes (N : L → Finset R) (D : Finset R) :=
  ∃ f : L → R, Function.Injective f ∧ ∀ i, f i ∈ N i \ D

private lemma hall (N : L → Finset R) (D : Finset R) : Routes N D ↔
    ∀ A : Finset L, A.card ≤ (A.biUnion N \ D).card := by
  unfold Routes; rw [← all_card_le_biUnion_card_iff_exists_injective]; apply forall_congr' ; intro A
  have eq : A.biUnion (fun i ↦ N i \ D) = A.biUnion N \ D := by ext x; simp; tauto
  rw [eq]

/-- **Sharp reserve for arbitrary site failures.** Surviving one-to-one assignments exist
after every deletion of at most $b$ sites exactly when each nonempty finite request set has
at least its own size plus $b$ distinct neighbors. Necessity erases just enough members of
a deficient neighborhood; sufficiency is Hall's theorem on the surviving lists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan defines bipartite vertex expansion. This
additive reserve threshold under global neighbor failures is derived here. -/
theorem reserve (N : L → Finset R) (b : ℕ) :
    (∀ D : Finset R, D.card ≤ b → Routes N D) ↔
      ∀ A : Finset L, A.Nonempty → A.card+b ≤ (A.biUnion N).card := by
  constructor
  · intro robust A ne; by_contra! bad
    let U := A.biUnion N; let d := min b U.card
    obtain ⟨D,sub,size⟩ := U.exists_subset_card_eq (min_le_right b U.card)
    have small : D.card ≤ b := size.trans_le (min_le_left ..)
    have h := (hall N D).mp (robust D small) A; change A.card ≤ (U \ D).card at h
    rw [card_sdiff_of_subset sub,size] at h; change U.card-min b U.card ≥ A.card at h
    have pos := card_pos.mpr ne; change U.card < A.card+b at bad; omega
  · intro h D small; apply (hall N D).mpr; intro A; by_cases ne : A.Nonempty
    · have n := h A ne; rw [card_sdiff]
      have k := card_le_card (inter_subset_left (s₁ := D) (s₂ := A.biUnion N)); omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

/-- **Exact weighted obstruction.** Charge a nonnegative integer cost $w(j)$ to each site $j$.
The following are equivalent: for every finite failure set $D$ of total cost at most $b$ there
exists a one-to-one assignment of neighbors to requests avoiding $D$ (the assignment may depend
on $D$); and for every nonempty finite request set $A$ with neighborhood $U$, every subset of $U$
of size $|U|-|A|+1$ when $|U|\ge|A|$, and of size zero otherwise, has total cost greater than
$b$. In particular a request set that already fails Hall's condition gives an obstruction of
cost zero. Failure costs need not be positive or distinct.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. The book's expansion parameter counts sites equally.
This weighted fault threshold is proved here using surviving Hall inequalities. -/
theorem costs (N : L → Finset R) (w : R → ℕ) (b : ℕ) :
    (∀ D : Finset R, (∑ j ∈ D, w j) ≤ b → Routes N D) ↔
      ∀ A : Finset L, A.Nonempty → let U := A.biUnion N
        ∀ E ⊆ U, E.card = U.card-(A.card-1) → b < ∑ j ∈ E, w j := by
  constructor
  · intro h A ne U E sub eq; by_contra! small
    have bound := (hall N E).mp (h E small) A; change A.card ≤ (U \ E).card at bound
    rw [card_sdiff_of_subset sub,eq] at bound; have pos := card_pos.mpr ne; omega
  · intro h D small; apply (hall N D).mpr; intro A; by_contra! bad
    let U := A.biUnion N
    have ne : A.Nonempty := card_pos.mp (by omega)
    have hU := h A ne
    have bound : U.card-(A.card-1) ≤ (U ∩ D).card := by
      change (U \ D).card < A.card at bad; rw [card_sdiff,inter_comm D U] at bad
      have le := card_le_card (inter_subset_left (s₁ := U) (s₂ := D)); omega
    obtain ⟨E,sub,eq⟩ := (U ∩ D).exists_subset_card_eq bound
    have pricey := hU E (sub.trans inter_subset_left) eq
    have cheap := sum_le_sum_of_subset_of_nonneg (f := w) (sub.trans inter_subset_right) (by simp)
    omega

end MathlibExt.Combinatorics.NeighborReserveCertificates
