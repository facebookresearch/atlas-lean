/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Financing unanimous consent to the sale of a jointly held asset -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConsentSaleFinance
open Finset

/-- **Minimum bill at a given headline price.** Owners have positive shares $a_i$ summing
to one and nonnegative reservation payments $v_i$. At headline $p$ everyone gets their
share of $p$. Each owner can also receive a separate supplement to reach their individual
reservation payment. Consent at equality is permitted. The least aggregate bill at this
headline adds the shortfalls to $p$, before enforcing the caps on supplements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, discusses shares and
voting. The cash bill for unanimous participation in a sale is defined here. -/
def bill {I : Type*} [Fintype I] (a v : I → ℝ) (p : ℝ) := p+∑ i, max 0 (v i - a i * p)

/-- **Least price of unanimous consent with capped supplements.** Write $L$ for the
larger of zero and the largest ratio $(v_i-c_i)/a_i$ of uncovered value to share, where
$c_i≥0$ caps the supplement. Write $T$ for the smallest $v_i/a_i$. A nonnegative
headline permits consent exactly from $L$ upward. Its cheapest bill is the sum of
reservation values plus the sum of any headline overpayments. Among feasible headlines
all and only those from $L$ through $\max(L,T)$ minimize the bill. If $L\ge T$, the
optimum headline is unique; if $L<T$, a nondegenerate interval of headlines can change
how payments are labelled without changing their total. All owners' constraints hold individually.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, gives a shareholder
rule. The capped supplements and optimal headline interval are proved here. -/
theorem finance {I : Type*} [Fintype I] [Nonempty I] (a v c : I → ℝ) (share : ∀ i, 0 < a i)
    (total : ∑ i, a i = 1) (cap : ∀ i, 0 ≤ c i) :
    let ok := fun p : ℝ => 0 ≤ p ∧ ∃ b : I → ℝ,∀ i, b i ∈ Set.Icc 0 (c i) ∧ v i ≤ a i * p + b i
    let L := max 0 (univ.sup' univ_nonempty (fun i => (v i - c i) / a i))
    let T := univ.inf' univ_nonempty (fun i => v i / a i)
    (∀ p, ok p ↔ L ≤ p) ∧ (∀ p, bill a v p=(∑ i, v i)+∑ i, max 0 (a i * p - v i)) ∧
      (∀ p, ok p → IsLeast {s | ∃ b : I → ℝ, (∀ i, b i ∈ Set.Icc 0 (c i) ∧ v i ≤ a i * p + b i) ∧
        s=p+∑ i, b i} (bill a v p)) ∧ ∀ p, ok p → bill a v L ≤ bill a v p ∧
          (bill a v p=bill a v L ↔ p ≤ max L T) := by
  classical
  intro ok L T
  let B := fun p i => max 0 (v i - a i * p)
  have feasible p : ok p ↔ L ≤ p := by
    dsimp [ok, L]; rw [max_le_iff, sup'_le_iff]; constructor
    · rintro ⟨np, b, all⟩; refine ⟨np, fun i _ => (div_le_iff₀ (share i)).2 ?_⟩
      have h := all i; nlinarith [h.1.2, h.2]
    · rintro ⟨np, all⟩; refine ⟨np, B p, fun i => ⟨⟨le_max_left .., max_le (cap i) ?_⟩, ?_⟩⟩
      · have z := (div_le_iff₀ (share i)).1 (all i (mem_univ _)); nlinarith
      · dsimp [B]; linarith [le_max_right 0 (v i - a i * p)]
  have repr p : bill a v p=(∑ i, v i)+∑ i, max 0 (a i * p - v i) := by
    have sum : ∑ i, a i * p=p := by rw [← sum_mul, total, one_mul]
    dsimp [bill]; conv_lhs => lhs; rw [← sum]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _; grind
  have monotone {x y : ℝ} (xy : x ≤ y) i : max 0 (a i * x - v i) ≤ max 0 (a i * y - v i) :=
    max_le_max_left _ (sub_le_sub_right (mul_le_mul_of_nonneg_left xy (share i).le) _)
  refine ⟨feasible, repr, ?_, ?_⟩
  · intro p hp; obtain ⟨_, b, all⟩ := hp
    have lb i : B p i ≤ b i := max_le (all i).1.1 (by linarith [(all i).2])
    refine ⟨⟨B p, fun i => ⟨⟨le_max_left .., (lb i).trans (all i).1.2⟩, ?_⟩, rfl⟩, ?_⟩
    · dsimp [B]; linarith [le_max_right 0 (v i - a i * p)]
    · rintro _ ⟨z, safe, rfl⟩; exact add_le_add_right (sum_le_sum (fun i _ =>
        max_le (safe i).1.1 (by linarith [(safe i).2]))) _
  · intro p hp; have lp := (feasible p).1 hp; rw [repr, repr]; refine ⟨?_, ?_⟩
    · exact add_le_add_right (sum_le_sum (fun i _ => monotone lp i)) _
    · constructor
      · intro e; by_contra! gt; obtain ⟨lt, tp⟩ := max_lt_iff.mp gt
        obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty (fun i => v i / a i)
        change T=v j / a j at hj; have vj := (div_lt_iff₀ (share j)).1 (hj ▸ tp)
        have strict : max 0 (a j * L - v j) < max 0 (a j * p - v j) := by
          rw [max_eq_right (by nlinarith : 0 ≤ a j * p - v j)]; apply max_lt <;>
            nlinarith [mul_pos (share j) (sub_pos.mpr lt)]
        have less := sum_lt_sum (fun i (_ : i ∈ univ) => monotone lp i) ⟨j, mem_univ j, strict⟩
        linarith
      · intro bound; rcases le_max_iff.mp bound with u|u
        · rw [le_antisymm u lp]
        · have zero x (hx : x ≤ T) i : max 0 (a i * x - v i)=0 := by
            have h := le_div_iff₀ (share i) |>.mp (hx.trans (inf'_le _ (mem_univ i)))
            exact max_eq_left (by linarith only [h])
          simp only [zero p u, zero L (lp.trans u)]

end MathlibExt.GameTheory.ConsentSaleFinance
