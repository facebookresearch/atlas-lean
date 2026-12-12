/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Weighted quadratic forecast scores when outcomes are grouped -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CoarsenedQuadraticScore

open Finset

/-- **Expected weighted quadratic reward.** Under the true law $p$, reporting $q$ earns
in outcome $i$ the amount $2q_i/h_i-\sum_k q_k^2/h_k$, with positive reference weights
$h_i$. For laws of mass one this defines a strictly proper score. Reference weights need
not themselves have mass one. A group of outcomes inherits the sum of its members' weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.5(a), p. 298, asks for properness of
power scores, including exponent two. The weighted quadratic convention is defined here. -/
def score {I : Type*} [Fintype I] (h p q : I → ℝ) := ∑ i, p i * (2 * q i / h i-∑ k, (q k) ^ 2 / h k)

/-- **Exact score regret and strictness.** Let every reference weight $h_i$ be strictly positive.
The expected score at the true law minus the score at a report is $\sum_i(p_i-q_i)^2/h_i$ when true
probabilities sum to one. The regret is zero only at the true report. The identity also evaluates
off-simplex reports, though a probability forecast requires nonnegative coordinates with unit sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.5(a), p. 298, treats proper scores.
The weighted quadratic regret identity is proved here. -/
theorem regret {I : Type*} [Fintype I] (h p q : I → ℝ) (pos : ∀ i, 0 < h i)
    (mass : (∑ i, p i) = 1) :
    let D := score h p p - score h p q
    D = (∑ i, (p i - q i) ^ 2 / h i) ∧ 0 ≤ D ∧ (D=0 ↔ p=q) := by
  intro D; have eq : D = ∑ i, (p i - q i) ^ 2 / h i := by
    dsimp [D, score]; simp_rw [mul_sub, sum_sub_distrib,← sum_mul, mass, one_mul]
    simp only [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have nn i : 0 ≤ (p i - q i) ^ 2 / h i := div_nonneg (sq_nonneg _) (pos i).le
  refine ⟨eq, eq ▸ sum_nonneg (fun i _ => nn i), ?_⟩
  rw [eq, sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
  constructor
  · intro z; funext i; have t := z i (mem_univ _); exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp t).resolve_right (pos i).ne'))
  · rintro rfl; simp

/-- **Exact loss of regret under outcome coarsening.** Group fine outcomes by a map to a finite
coarse alphabet with no empty groups, every reference weight $h_i$ being strictly positive. Let
$d_i$ be the forecast residual (truth minus report), $H_j$ the total reference weight in group $j$,
and $D_j$ its total residual. The weighted sum of squares $\sum_i d_i^2/h_i$ minus its coarse
version $\sum_j D_j^2/H_j$ is exactly $\sum_i (d_i-h_i D_{j(i)}/H_{j(i)})^2/h_i$. It is nonnegative
and vanishes precisely when residuals within each group are proportional to its reference weights.
The identity holds for arbitrary real residuals, including zero. It is the loss of score regret when
the true law has unit mass and truth, report and reference weights are all pooled, that is, summed
within each group.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.5(a), p. 298, gives a family of score
rules. The weighted grouping identity and equality test are proved here. -/
theorem grouping {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (tag : I → J) (h d : I → ℝ)
    (pos : ∀ i, 0 < h i) (onto : Function.Surjective tag) :
    let F := fun j => univ.filter (fun i => tag i=j); let H := fun j => ∑ i ∈ F j, h i
    let D := fun j => ∑ i ∈ F j, d i; let t := fun j => D j / H j
    let gap := (∑ i, (d i) ^ 2 / h i)-∑ j, (D j) ^ 2 / H j
    gap = (∑ i, (d i - h i * t (tag i)) ^ 2 / h i) ∧ 0 ≤ gap ∧
      (gap=0 ↔ ∀ i, d i=h i * t (tag i)) := by
  intro F H D t gap
  have positive (j) : 0 < H j := by
    obtain ⟨i, eq⟩ := onto j; exact sum_pos (fun k _ => pos k) ⟨i, mem_filter.mpr ⟨mem_univ _, eq⟩⟩
  have fiber (j) : (∑ i ∈ F j, (d i - h i * t (tag i)) ^ 2 / h i) =
      (∑ i ∈ F j, (d i) ^ 2 / h i) - (D j) ^ 2 / H j := by
    have per (i) (mem : i ∈ F j) : (d i - h i * t (tag i)) ^ 2 / h i =
        (d i) ^ 2 / h i - (d i) * (2 * t j) + h i * (t j) ^ 2 := by
      rw [(mem_filter.mp mem).2]; field_simp [(pos i).ne']; ring
    rw [sum_congr rfl per, sum_add_distrib, sum_sub_distrib,← sum_mul,← sum_mul]
    change _ - D j * (2 * t j) + H j * (t j) ^ 2 = _; dsimp [t]; field_simp [(positive j).ne']; ring
  have eq : gap = ∑ i, (d i - h i * t (tag i)) ^ 2 / h i := by
    rw [← sum_fiberwise univ tag]; change _ = ∑ j,∑ i ∈ F j, _
    simp_rw [fiber]; rw [sum_sub_distrib]; dsimp [gap, F]; rw [sum_fiberwise]
  have nn i : 0 ≤ (d i - h i * t (tag i)) ^ 2 / h i := by positivity [pos i]
  refine ⟨eq, eq ▸ sum_nonneg (fun i _ => nn i), ?_⟩
  rw [eq, sum_eq_zero_iff_of_nonneg (fun i _ => nn i)]
  constructor
  · intro z i; have v := z i (mem_univ _); exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp v).resolve_right (pos i).ne'))
  · intro z i _; rw [z i]; simp

end MathlibExt.GameTheory.CoarsenedQuadraticScore
