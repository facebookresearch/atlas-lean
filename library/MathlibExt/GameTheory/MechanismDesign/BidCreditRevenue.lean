/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Side-specific revenue readings when auction bid credits change -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BidCreditRevenue
open Finset

/-- **Revenue in two-bidder second-price sales with a preferred score.** In contest $i$
the preferred bid is $p_i>0$ and the rival bid is $p_i t_i>0$. A common multiplier
$c≥1$ applies to the preferred score, with ties going to that bidder. A winning preferred
bid pays the rival score divided by $c$; a winning rival pays the preferred score. We
sum the seller's cash receipts over finitely many contests, not the winning scores. Positive
contest weights may be absorbed in $p_i$ without changing the ratio $t_i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, describes the
second-price rule. The preferred score and critical cash payments are defined here. -/
def receipts {I : Type*} [Fintype I] (p t : I → ℝ) (c : ℝ) :=
  ∑ i, if c < t i then p i * c else p i * t i / c

/-- **A credit interval has distinct left-limit and tie-price candidates.** Partition
any compact credit range in $[1,∞)$ into finitely many nondegenerate cells $[a_j,b_j)$,
with no contest switching strictly inside a cell. Include the upper endpoint separately.
The revenue supremum is the largest among actual cell-start receipts, cell-end limits
computed with the cell's original winners, and the final actual receipt. It is attained
exactly if an actual listed receipt realizes that value. Every credit strictly inside a cell
is worse than at least one of that cell's endpoint readings when the contest collection is
nonempty. At a cell end $b$, the left limit minus the actual reading equals the sum of
$p_i(b-1)$ over precisely the contests switching there. Partition cells may overlap;
the theorem only needs their union and the extra endpoint, not a particular ordering.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, specifies a sale
price. The supremum, its attainment test and the tie-price correction are proved here. -/
theorem bestCredit {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (p t : I → ℝ) (pos : ∀ i, 0 < p i) (ratio : ∀ i, 0 < t i) (a b : J → ℝ)
    (floor : ∀ j, 1 ≤ a j) (width : ∀ j, a j < b j) (whole : ∀ i j, t i ≤ a j ∨ b j ≤ t i)
    (H : ℝ) (endH : 1 ≤ H) :
    let R := receipts p t; let span := {c | c=H ∨ ∃ j, c ∈ Set.Ico (a j) (b j)}
    let F := fun j (c : ℝ) => ∑ i, if a j < t i then p i * c else p i * t i / c
    let actual := insert (R H) (univ.image fun j => R (a j))
    let grid := actual ∪ univ.image fun j => F j (b j); let M := grid.max' (by simp [grid, actual])
    IsLUB (R '' span) M ∧ ((∃ c ∈ span, R c=M) ↔ M ∈ actual) ∧
      (∀ j c, c ∈ Set.Ioo (a j) (b j) → R c < max (R (a j)) (F j (b j))) ∧
      (∀ j, F j (b j) - R (b j)=∑ i, if t i=b j then p i * (b j - 1) else 0) ∧ 0 ≤ R H := by
  classical
  intro R span F actual grid M
  have pa j : 0 < a j := by linarith [floor j]
  have pb j := (pa j).trans (width j)
  have cell j c (hc : c ∈ Set.Ico (a j) (b j)) : R c=F j c := by
    apply sum_congr rfl; intro i _; rcases whole i j with z|z <;> split_ifs <;> grind [hc.1, hc.2]
  have left j := cell j (a j) ⟨le_rfl, width j⟩
  have below x (hx : x ∈ grid) : x ≤ M := le_max' grid x hx
  have actualLe x (hx : x ∈ actual) := below x (mem_union_left _ hx)
  have start j : R (a j) ∈ actual := mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  have limit j : F j (b j) ≤ M := below _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  have inner j c (hc : c ∈ Set.Ioo (a j) (b j)) : R c < max (R (a j)) (F j (b j)) := by
    let u := a j; let v := b j; let A := ∑ i, if u < t i then p i else 0
    let B := ∑ i, if u < t i then 0 else p i * t i
    have ff x : F j x=A * x + B / x := by
      dsimp [F, A, B, u]; rw [sum_mul, sum_div,← sum_add_distrib]; apply sum_congr rfl
      intro i _; split_ifs <;> ring
    have bn : 0 ≤ B := sum_nonneg (fun i _ => by
      have pp := pos i; have tt := ratio i; split_ifs <;> positivity)
    have ac : B=0 → 0 < A := by
      intro z; have every := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) =>
        show 0 ≤ (if u < t i then 0 else p i * t i) by
          have pp := pos i; have tt := ratio i; split_ifs <;> positivity)).1 z
      have wins i : u < t i := by
        by_contra! h; have e := every i (mem_univ _)
        simp [h.not_gt] at e; grind [mul_pos (pos i) (ratio i)]
      dsimp [A]; simp only [wins, ite_true]; exact sum_pos (fun i _ => pos i) univ_nonempty
    have pc := (pa j).trans hc.1; rw [cell _ _ ⟨hc.1.le, hc.2⟩, left, ff, ff, ff]
    by_cases z : B=0
    · simp only [z, zero_div, add_zero]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hc.2 (ac z)) (le_max_right ..)
    · have bp := lt_of_le_of_ne bn (Ne.symm z)
      have gain : 0 < B * (c - u) * (v - c) / (u * v * c) := by
        apply div_pos (mul_pos (mul_pos bp (sub_pos.mpr hc.1)) (sub_pos.mpr hc.2))
        exact mul_pos (mul_pos (pa j) (pb j)) pc
      have sec : (v - c) * (A * u + B / u) + (c - u) * (A * v + B / v) - (v - u) * (A * c + B / c)=
          (v - u) * (B * (c - u) * (v - c) / (u * v * c)) := by
        have un : u ≠ 0 := (pa j).ne'; have vn : v ≠ 0 := (pb j).ne'
        field_simp [un, vn, pc.ne']; ring
      by_contra! no; have l := (max_le_iff.mp no).1; have r := (max_le_iff.mp no).2
      nlinarith only [sec, mul_pos (sub_pos.mpr (width j)) gain,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.2.le) (sub_nonpos.mpr l),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.1.le) (sub_nonpos.mpr r)]
  have bound : ∀ c ∈ span, R c ≤ M := by
    rintro c (rfl|⟨j, hc⟩)
    · exact actualLe _ (mem_insert_self ..)
    rcases eq_or_lt_of_le hc.1 with eq|lt
    · rw [← eq]; exact actualLe _ (start j)
    · exact (inner j c ⟨lt, hc.2⟩).le.trans (max_le (actualLe _ (start j)) (limit j))
  have realVal x (h : x ∈ actual) : x ∈ R '' span := by
    rcases mem_insert.mp h with rfl|rest
    · exact ⟨_, Or.inl rfl, rfl⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp rest; exact ⟨_, Or.inr ⟨j, le_rfl, width j⟩, rfl⟩
  refine ⟨⟨by rintro _ ⟨x, h, rfl⟩; exact bound x h, ?_⟩,⟨?_, realVal M⟩, inner, ?_, ?_⟩
  · intro y hy; have hi := max'_mem grid (by simp [grid, actual]); change M ∈ grid at hi
    rcases mem_union.mp hi with act|lim
    · exact hy (realVal _ act)
    obtain ⟨j, _, e⟩ := mem_image.mp lim; rw [← e]
    have con : ContinuousAt (F j) (b j) := by
      have term i : ContinuousAt
          (fun c : ℝ => if a j < t i then p i * c else p i * t i / c) (b j) := by
        by_cases h : a j < t i <;> simp only [h, ite_true, ite_false] <;>
          fun_prop (disch := exact (pb j).ne')
      dsimp [F]; fun_prop (disch := exact term _)
    have near : b j ∈ closure (Set.Ico (a j) (b j)) := by
      rw [closure_Ico (width j).ne]; exact ⟨(width j).le, le_rfl⟩
    have hsub : F j '' Set.Ico (a j) (b j) ⊆ Set.Iic y := by
      rintro _ ⟨c, hc, rfl⟩; rw [← cell j c hc]; exact hy ⟨c, Or.inr ⟨j, hc⟩, rfl⟩
    exact (closure_minimal hsub isClosed_Iic) (mem_closure_image con near)
  · rintro ⟨c, h, e⟩; rcases h with rfl|⟨j, hc⟩
    · exact e ▸ mem_insert_self ..
    rcases eq_or_lt_of_le hc.1 with eq|lt
    · rw [← e,← eq]; exact start _
    · have v := inner j c ⟨lt, hc.2⟩; linarith only [e, v, max_le (actualLe _ (start j)) (limit j)]
  · intro j; dsimp [R, F, receipts]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rcases whole i j with h | h <;> split_ifs <;>
      grind [width j]
  · dsimp [R, receipts]; apply sum_nonneg; intro i _; have ph : 0 < H := by linarith
    have pp := pos i; have tt := ratio i; split_ifs <;> positivity

end MathlibExt.GameTheory.BidCreditRevenue
