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

/-! # The gain from finer binary forecasts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForecastRefinement

open Finset

/-- **Expected two-outcome quadratic score.** A forecast puts probability $q$ on success and
$1-q$ on failure. Its reward is twice the reported probability of the realized outcome less
the sum of both squared reports. The success frequency $p$ weights the two possible rewards;
the resulting polynomial extends from probabilities in $[0,1]$ to all real inputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives the quadratic
score on the probability simplex. Its binary expectation is defined here. -/
def expected (p q : ℝ) := 2 * (p * q + (1 - p) * (1 - q)) - (q ^ 2 + (1 - q) ^ 2)

/-- **Pooling identity at a calibrated mean.** For a finite family of rates $p_i$ with
nonnegative weights $w_i$, let $m$ satisfy $(\sum w_i)m=\sum w_i p_i$. Replacing one common
report $q$ by the separate rates gives twice the weighted within-group squared deviations
about $m$, plus twice the total weight times $(m-q)^2$. In particular $q=m$ is an optimal
common report and the refinement gain there vanishes exactly when every positive-weight rate
equals $m$. No division by the total weight is used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, states the scoring rule.
The weighted pooling formula and the criterion for zero gain are proved here. -/
theorem pooling {I : Type*} [Fintype I] (w p : I → ℝ) (m q : ℝ) (hw : ∀ i, 0 ≤ w i)
    (center : (∑ i, w i) * m = ∑ i, w i * p i) :
    let gain := fun r => ∑ i, w i * (expected (p i) (p i) - expected (p i) r)
    gain q = gain m + 2 * (∑ i, w i) * (m - q) ^ 2 ∧ gain m = 2*∑ i, w i * (p i - m) ^ 2 ∧
      gain m ≤ gain q ∧ (gain m=0 ↔ ∀ i, 0 < w i → p i=m) := by
  intro gain
  have raw (r : ℝ) : gain r = 2*∑ i, w i * (p i - r) ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [expected]; ring
  have idn : gain q = gain m + 2 * (∑ i, w i) * (m - q) ^ 2 := by
    have diff : ∑ i, w i * ((p i - q) ^ 2 - (p i - m) ^ 2) = (∑ i, w i) * (m - q) ^ 2 := by
      calc
        _ = ∑ i, ((w i * p i) * (2 * (m - q)) + w i * (q ^ 2 - m ^ 2)) := by
          apply sum_congr rfl; intro i _; ring
        _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← center]; ring
    simp_rw [mul_sub] at diff; rw [sum_sub_distrib] at diff
    rw [raw, raw]; linarith
  have nn (i : I) : 0 ≤ w i * (p i - m) ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
  refine ⟨idn, raw m, ?_, ?_⟩
  · rw [idn]; have sw : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
    exact le_add_of_nonneg_right (by positivity)
  · rw [raw]; constructor
    · intro h i hi; have le := single_le_sum (fun i _ => nn i) (mem_univ i)
      have z : w i * (p i - m) ^ 2=0 := by linarith [nn i]
      have eq := (mul_eq_zero.mp z).resolve_left hi.ne'; exact sub_eq_zero.mp (by simpa using eq)
    · intro h; suffices (∑ i, w i * (p i - m) ^ 2)=0 by rw [this, mul_zero]
      apply sum_eq_zero; intro i _; rcases (hw i).eq_or_lt with z|z
      · rw [← z, zero_mul]
      · rw [h i z]; ring

/-- **Refinement dividend across two levels.** Split each of finitely many groups into finitely
many cells, with nonnegative weights $w_{ji}$ and respective success rates $p_{ji}$. If each
group reports its weighted rate $m_j$, then replacing a single common report $q$ by these
group reports adds exactly $2\sum_j W_j(m_j-q)^2$ to the weighted sum of the cellwise expected
scores (the overall expected score if the weights sum to one), where $W_j$ is
the mass of group $j$. This is positive precisely when some group of positive mass disagrees
with the old report, including when other groups have zero mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives the quadratic
reward. The two-level gain, strictness and zero-weight cases are proved here. -/
theorem refinement {J I : Type*} [Fintype J] [Fintype I] (w p : J → I → ℝ) (m : J → ℝ)
    (q : ℝ) (hw : ∀ j i, 0 ≤ w j i) (hc : ∀ j, (∑ i, w j i) * m j = ∑ i, w j i * p j i) :
    let W := fun j => ∑ i, w j i
    let G := ∑ j,∑ i, w j i * (expected (p j i) (m j) - expected (p j i) q)
    G = 2*∑ j, W j * (m j - q) ^ 2 ∧ (0 < G ↔ ∃ j, 0 < W j ∧ m j ≠ q) := by
  intro W G
  have Wn (j : J) : 0 ≤ W j := sum_nonneg fun i _ => hw j i
  have idn : G = 2*∑ j, W j * (m j - q) ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro j _
    have h := (pooling (w j) (p j) (m j) q (hw j) (hc j)).1
    simp_rw [mul_sub] at h ⊢; simp_rw [sum_sub_distrib] at h ⊢; dsimp [W]; linarith
  refine ⟨idn, ?_⟩; rw [idn]
  have nn (j : J) : 0 ≤ W j * (m j - q) ^ 2 := mul_nonneg (Wn j) (sq_nonneg _)
  constructor
  · intro pos; by_contra! h
    have z : (∑ j, W j * (m j - q) ^ 2)=0 := by
      apply sum_eq_zero; intro j _; rcases (Wn j).eq_or_lt with a|a
      · rw [← a, zero_mul]
      · rw [h j a]; ring
    rw [z] at pos; linarith
  · rintro ⟨j, hj, ne⟩; have le := single_le_sum (fun j _ => nn j) (mem_univ j)
    nlinarith [mul_pos hj (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]

end MathlibExt.GameTheory.ForecastRefinement
