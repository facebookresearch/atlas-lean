/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What moving the last two buyers reveals -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityOfferSwapSales
open Finset

/-- **Receipts contributed by two buyers at the end of a priority offer.** A state
is the set of available buyers. The offer reaches the named pair only if everyone
outside $T$ is absent; buyers in $T$ other than that pair are then skipped. Offer
the unit first to $i$, then to $j$, at their own public prices; no acceptance pays
zero. Sum receipts with the given state weights. Any earlier sale is unchanged when
the last two names are reversed, so it cancels in their receipt difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses feasible
payoff comparisons. The public priority-sale experiment is specified here. -/
def quote {A : Type*} [DecidableEq A] (p : A → ℝ) (f : Finset A → ℝ) (T : Finset A) (i j : A) :=
  ∑ S ∈ T.powerset, f S * (if i ∈ S then p i else if j ∈ S then p j else 0)

/-- **All swap readings determine exactly the multiple-buyer availability states.**
Take finitely many buyers at pairwise different public prices and compare two tables
of real state weights. For each eligible set and every distinct pair in it, observe
the receipt change from reversing their priority. The complete tables of changes
agree exactly when the state weights agree on every set of at least two available
buyers. Nothing is learned about empty or singleton states from these changes alone.
For a further fixed sales rule paying zero on no sale and the buyer's own price on a
singleton, equality of its total receipts adds exactly one constraint: the weighted
sum of singleton prices agrees. Its receipt on multiple-buyer states may be specified
arbitrarily but must be the same function in both comparisons. No independence,
probability normalization or seller observation of the individual states is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
payoff comparisons. The information revealed by priority switches is derived here. -/
theorem recover {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ) (sep : Function.Injective p)
    (f g : Finset A → ℝ) (sale : Finset A → ℝ) :
    let swap := fun w T i j => quote p w T i j - quote p w T j i
    let obs := ∀ T : Finset A,∀ i ∈ T,∀ j ∈ T, i≠j → swap f T i j=swap g T i j
    let single := fun w : Finset A → ℝ => ∑ i, p i * w {i}
    let total := fun w => single w+
      ∑ S ∈ (univ : Finset A).powerset, if 2≤S.card then sale S * w S else 0
    (obs ↔ ∀ S : Finset A, 2≤S.card → f S=g S) ∧ (obs → (total f=total g ↔ single f=single g)) := by
  classical
  intro swap obs single total
  let term := fun (w : Finset A → ℝ) (i j : A) (S : Finset A) => if i ∈ S ∧ j ∈ S then w S else 0
  have readout w T i j : swap w T i j=(p i - p j)*∑ S ∈ T.powerset, term w i j S := by
    dsimp [swap, quote]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro S _
    by_cases ii : i ∈ S <;> by_cases jj : j ∈ S <;> simp [term, ii, jj]; ring
  have pair {S : Finset A} {i j : A} (ii : i ∈ S) (jj : j ∈ S) (ne : i≠j) : 2≤S.card := by
    have sub : ({i, j} : Finset A) ⊆ S := insert_subset ii (singleton_subset_iff.mpr jj)
    simpa [ne] using card_le_card sub
  have law : obs ↔ ∀ S : Finset A, 2≤S.card → f S=g S := by
    constructor
    · intro h T; induction T using Finset.strongInductionOn with
      | _ T ih =>
        intro size; obtain ⟨i, ii, j, jj, ne⟩ := Finset.one_lt_card.mp size
        have v := h T i ii j jj ne; rw [readout, readout] at v
        have all := mul_left_cancel₀ (sub_ne_zero.mpr (sep.ne ne)) v
        have mem : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
        have e1 := sum_erase_add T.powerset (term f i j) mem
        have e2 := sum_erase_add T.powerset (term g i j) mem
        have eq : (∑ S ∈ T.powerset.erase T, term f i j S)=
            ∑ S ∈ T.powerset.erase T, term g i j S := by
          apply sum_congr rfl; intro S hs; have m := mem_erase.mp hs
          dsimp [term]; split_ifs with both
          · exact ih S (ssubset_of_subset_of_ne (mem_powerset.mp m.2) m.1) (pair both.1 both.2 ne)
          · rfl
        have same : term f i j T=term g i j T := by linarith only [all, e1, e2, eq]
        simpa [term, ii, jj] using same
    · intro cells T i _ j _ ne; rw [readout, readout]; congr 1; apply sum_congr rfl
      intro S _; dsimp [term]; split_ifs with h
      · exact cells S (pair h.1 h.2 ne)
      · rfl
  refine ⟨law, ?_⟩; intro h
  have eq : (∑ S ∈ (univ : Finset A).powerset, if 2≤S.card then sale S * f S else 0)=
      ∑ S ∈ (univ : Finset A).powerset, if 2≤S.card then sale S * g S else 0 := by
    apply sum_congr rfl; intro S _; split_ifs with both
    · rw [(law.1 h) S both]
    · rfl
  dsimp only [total]; rw [eq]; exact add_left_inj _

end MathlibExt.GameTheory.PriorityOfferSwapSales
