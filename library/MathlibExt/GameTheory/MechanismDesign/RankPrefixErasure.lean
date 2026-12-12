/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Simultaneous worst erasures for a menu of posted prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RankPrefixErasure

open Finset

/-- **Demand remaining after bidder removals.** A group has $n$ bidders indexed from zero
in decreasing bid order. A bidder buys at price $p$ if its bid is at least $p$, including
ties. The removed set is ignored before counting purchases. Entries of the bid sequence at
indices $n$ or larger have no economic significance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, gives the fixed-price
revenue benchmark. Residual demand after removals is defined here. -/
def demand (n : ℕ) (b : ℕ → ℝ) (p : ℝ) (D : Finset ℕ) :=
  (((range n).filter (fun i => p ≤ b i)) \ D).card

/-- **Sharp demand loss simultaneously at every price.** At most $k$ bidders can be erased from a
group of size $n$ whose bids are nonincreasing in the index. Removing the indices below $\min(k,n)$,
which carry the highest bids, achieves surviving demand $\max(0,s-k)$ at every price at once, where
$s$ is demand without removals. No deletion of at most $k$ ranks can leave fewer sales. The same
erasure handles ties and prices that sell nothing or sell to everyone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, relates fixed-price
receipts to rank. The simultaneous erasure formula is proved here. -/
theorem least_demand (n k : ℕ) (b : ℕ → ℝ) (sorted : Antitone b) (p : ℝ) :
    let P := range (min n k); let s := demand n b p ∅
    demand n b p P = s - k ∧ ∀ D : Finset ℕ, D.card ≤ k → demand n b p P ≤ demand n b p D := by
  intro P s; let S := (range n).filter (fun i => p ≤ b i)
  have sc : s = S.card := by simp [s, S, demand]
  have sub : P ⊆ S ∨ S ⊆ P := by
    by_cases v : P ⊆ S
    · exact Or.inl v
    · obtain ⟨i, im, missing⟩ := not_subset.mp v; right; intro j jm
      have ii := mem_range.mp im; obtain ⟨jn, buy⟩ := mem_filter.mp jm
      have ji : j < i := by
        by_contra! no
        exact missing (mem_filter.mpr ⟨mem_range.mpr (by omega), buy.trans (sorted no)⟩)
      exact mem_range.mpr (by omega)
  have formula : demand n b p P = s - k := by
    change (S \ P).card = _; rw [sc]; have sz : S.card ≤ n := by
      simpa using (card_le_card (filter_subset (fun i => p ≤ b i) (range n)))
    have pc : P.card = min n k := card_range _
    rcases sub with small|large
    · rw [card_sdiff_of_subset small, pc]; omega
    · rw [sdiff_eq_empty_iff_subset.mpr large, card_empty]; have := card_le_card large; omega
  refine ⟨formula, ?_⟩; intro D cap; rw [formula, sc]; change S.card - k ≤ (S \ D).card
  rw [card_sdiff]; have le := card_le_card (inter_subset_left (s₁ := D) (s₂ := S)); omega

/-- **Pure saddle for posted prices against grouped erasures.** There are finitely many bidder
groups; in each group $i$ the bids are nonincreasing in the index, and at most $k_i$ of its $n_i$
bidders can be removed. The prefix deletions remove the indices below $\min(n_i,k_i)$ from every
group $i$, that is, its highest bids. For a finite nonempty menu of nonnegative prices, a maximizing
price after the prefix deletions and those same deletions form a saddle: changing only the price
cannot improve revenue, and at the chosen price no allowed erasures produce less. Indeed the prefix
deletions are worst at every menu price, so the guarantee is independent of whether price or
erasures are chosen first. Bidders are unit demand with unlimited supply.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.6.2, p. 280, optimizes a single
posted price on fixed bids. The grouped-erasure saddle is proved here. -/
theorem saddle {G : Type*} [Fintype G] (n k : G → ℕ) (b : G → ℕ → ℝ) (sort : ∀ i, Antitone (b i))
    (menu : Finset ℝ) (ne : menu.Nonempty) (nn : ∀ p ∈ menu, 0 ≤ p) :
    let P := fun i => range (min (n i) (k i))
    let ok := fun (D : G → Finset ℕ) =>
      ∀ i, D i ⊆ range (n i) ∧ (D i).card ≤ k i
    let R := fun p D => p * ∑ i, (demand (n i) (b i) p (D i) : ℝ)
    ok P ∧ ∃ p ∈ menu, (∀ q ∈ menu, R q P ≤ R p P) ∧
      ∀ q ∈ menu, ∀ D, ok D → R q P ≤ R q D := by
  intro P ok R; obtain ⟨p, mem, top⟩ := exists_max_image menu (fun q => R q P) ne
  refine ⟨fun i => ⟨range_mono (min_le_left ..), by simp [P]⟩, p, mem, top, ?_⟩
  intro q h D fit; apply mul_le_mul_of_nonneg_left _ (nn q h); apply sum_le_sum; intro i _
  exact_mod_cast (least_demand (n i) (k i) (b i) (sort i) q).2 (D i) (fit i).2

end MathlibExt.GameTheory.RankPrefixErasure
