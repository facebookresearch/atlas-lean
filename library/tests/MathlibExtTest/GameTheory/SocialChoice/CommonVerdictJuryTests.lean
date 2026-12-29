/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.CommonVerdictJury

/-!
# Tests for a jury with a common verdict

The cases of one voter for every $c$; of no common verdict ($c = 0$, three voters with $p = 3/4$:
$27/32$); of a common verdict for sure ($c = 1$); of fair votes ($p = 1/2$, three voters, every
$c$); the numbers for $p = 7/10$ and $c = 1/10$ ($21$ independent votes beat any number of copying
ones, $19$ do not, the limit $97/100$, and Hoeffding's bound with $100$ votes); the share of right
votes; and two votes with equal covariances on four outcomes. Every hypothesis is proved.
-/

open MathlibExt.GameTheory.SocialChoice.CommonVerdictJury Finset Filter Topology Real

namespace CommonVerdictJuryTests

/-! ### One voter -/

-- One voter is right with probability `p`, whatever the chance of a common verdict.
example (c p : ℝ) : majorityRight c p 1 = p := by
  obtain ⟨hM, hform, -⟩ := majorityRight_eq (c := c) (p := p)
  rw [hform 1 le_rfl, hM 1]
  simp [ProbabilityTheory.binomTail]
  ring

/-! ### No common verdict and always a common verdict -/

-- Without a common verdict, three voters with `p = 3/4` are right with probability `27/32`.
example : majorityRight 0 (3 / 4) 3 = 27 / 32 := by
  rw [(majorityRight_eq (c := 0) (p := 3 / 4)).1 3]
  simp [ProbabilityTheory.binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num

-- With `c = 1` and `n ≥ 1`, the total weight of a strict right majority is `p`.
example (p : ℝ) {n : ℕ} (hn : 1 ≤ n) : majorityRight 1 p n = p := by
  rw [(majorityRight_eq (c := 1) (p := p)).2.1 n hn]
  ring

/-! ### Fair votes -/

-- With `p = 1/2` the majority of three voters is right with probability `1/2`.
example (c : ℝ) : majorityRight c (1 / 2) 3 = 1 / 2 := by
  obtain ⟨hM, hform, -⟩ := majorityRight_eq (c := c) (p := 1 / 2)
  rw [hform 3 (by norm_num), hM 3]
  simp [ProbabilityTheory.binomTail, Finset.sum_Icc_succ_top, Nat.choose]
  norm_num
  ring

/-! ### Independent votes against copying ones -/

-- The majority of `21` independent votes with `p = 7/10` is right with probability above
-- `97/100`, and that of `19` below.
private theorem majority_21_19 :
    97 / 100 < majorityRight 0 (7 / 10) 21 ∧ majorityRight 0 (7 / 10) 19 < 97 / 100 := by
  obtain ⟨hM, -⟩ := majorityRight_eq (c := 0) (p := 7 / 10)
  rw [hM 21, hM 19]
  simp only [ProbabilityTheory.binomTail]
  norm_num [Finset.sum_Icc_succ_top, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]

-- With `p = 7/10` and `c = 1/10`, `21` independent votes are right more often than the majority
-- of any number of copying ones, whose ceiling is `97/100`.
example {n : ℕ} (hn : 1 ≤ n) :
    majorityRight (1 / 10) (7 / 10) n < majorityRight 0 (7 / 10) 21 := by
  have hceil := ((majorityRight_eq (c := 1 / 10) (p := 7 / 10)).2.2.2.1 (by norm_num) (by norm_num)
    (by norm_num) n hn).1
  have h21 := majority_21_19.1
  norm_num at hceil
  linarith

-- With `p = 7/10` and `c = 1/10`, `19` independent votes are not enough: some number of copying
-- votes is right more often.
example : ∃ n : ℕ, 1 ≤ n ∧ majorityRight 0 (7 / 10) 19 < majorityRight (1 / 10) (7 / 10) n := by
  have hlim := (majorityRight_eq (c := 1 / 10) (p := 7 / 10)).2.2.2.2 (by norm_num) (by norm_num)
  have h19 : majorityRight 0 (7 / 10) 19 < 1 - 1 / 10 * (1 - 7 / 10) := by
    have := majority_21_19.2
    norm_num
    linarith
  obtain ⟨n, hn, h1⟩ := ((hlim.eventually (lt_mem_nhds h19)).and (eventually_ge_atTop 1)).exists
  exact ⟨n, h1, hn⟩

-- With `p = 7/10` and `c = 1/10`, the majority of `21` voters is right with probability at least
-- `7/10` and less than `97/100`, and it tends to `97/100` as the number of voters grows.
example : 7 / 10 ≤ majorityRight (1 / 10) (7 / 10) 21 ∧
    majorityRight (1 / 10) (7 / 10) 21 < 97 / 100 ∧
    Tendsto (majorityRight (1 / 10) (7 / 10)) atTop (𝓝 (97 / 100)) := by
  obtain ⟨-, -, hodd, hceil, hlim⟩ := majorityRight_eq (c := 1 / 10) (p := 7 / 10)
  refine ⟨hodd (by norm_num) (by norm_num) (by norm_num) 21 ⟨10, rfl⟩, ?_, ?_⟩
  · have h := (hceil (by norm_num) (by norm_num) (by norm_num) 21 (by norm_num)).2
      (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := hlim (by norm_num) (by norm_num)
    norm_num at h
    exact h

-- Hoeffding's bound alone shows that `100` independent votes with `p = 7/10` beat any number of
-- votes that copy one verdict with probability `c = 1/10`: `e^{-8} ≤ 1/256 ≤ 3/100`.
example {n : ℕ} (hn : 1 ≤ n) :
    majorityRight (1 / 10) (7 / 10) n < majorityRight 0 (7 / 10) 100 := by
  obtain ⟨-, h2, -⟩ := independent_majority_beats (c := 1 / 10) (p := 7 / 10) (by norm_num)
    (by norm_num)
  refine h2 (by norm_num) 100 (by norm_num) ?_ n hn
  have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have e : exp (-2 * ((100 : ℕ) : ℝ) * (7 / 10 - 1 / 2) ^ 2) = (exp 1 ^ 8)⁻¹ := by
    rw [← exp_nat_mul, ← exp_neg]
    norm_num
  have h8 : (2 : ℝ) ^ 8 ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he 8
  rw [e]
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 2 ^ 8) h8
  norm_num at this ⊢
  linarith

-- With `p = 7/10` and `c = 1/10` some number of independent votes beats every number of copying
-- ones.
example : ∃ m : ℕ, ∀ n, 1 ≤ n →
    majorityRight (1 / 10) (7 / 10) n < majorityRight 0 (7 / 10) m :=
  (independent_majority_beats (c := 1 / 10) (p := 7 / 10) (by norm_num) (by norm_num)).2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The share of right votes -/

-- With `c = 1/10`, `p = 7/10` and `n = 10` the share of right votes has variance
-- `21/100 · 19/100`.
example : MathlibExt.Probability.FiniteProbability.variance (juryLaw (1 / 10) (7 / 10))
    (fun x : Fin 10 → Bool => ((univ.filter fun i => x i = true).card : ℝ) / 10) =
      21 / 100 * (19 / 100) := by
  have h := (share_mean_variance (c := 1 / 10) (p := 7 / 10) (n := 10) (by norm_num)).2.1
  simp only [Nat.cast_ofNat] at h
  rw [h]
  norm_num

-- With `c = 1/10` and `p = 7/10` the share of right votes has mean `7/10` for `10` voters, and
-- variance at least `21/1000` for every `n ≥ 1`.
example {n : ℕ} (hn : 1 ≤ n) :
    MathlibExt.Probability.FiniteProbability.expectation (juryLaw (1 / 10) (7 / 10))
      (fun x : Fin 10 → Bool => ((univ.filter fun i => x i = true).card : ℝ) / 10) = 7 / 10 ∧
    21 / 1000 ≤ MathlibExt.Probability.FiniteProbability.variance (juryLaw (1 / 10) (7 / 10))
      (fun x : Fin n → Bool => ((univ.filter fun i => x i = true).card : ℝ) / n) := by
  have h := (share_mean_variance (c := 1 / 10) (p := 7 / 10) (n := 10) (by norm_num)).1
  simp only [Nat.cast_ofNat] at h
  refine ⟨h, ?_⟩
  have h' := (share_mean_variance (c := 1 / 10) (p := 7 / 10) hn).2.2 (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h' ⊢
  linarith

/-! ### Two votes with equal covariances -/

-- Two votes on four outcomes with weights `3/8, 1/8, 1/8, 3/8`: both have variance `1/4` and
-- covariance `1/8`. Their mean has variance `3/16`, the weights `(1/4, 3/4)` give `13/64`, and
-- no weights summing to `1` do better than the mean.
private theorem two_votes :
    let P : Fin 4 → ℝ := ![3 / 8, 1 / 8, 1 / 8, 3 / 8]
    let X : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![1, 0, 1, 0]]
    MathlibExt.Probability.FiniteProbability.variance P (fun a => (∑ i, X i a) / 2) = 3 / 16 ∧
    MathlibExt.Probability.FiniteProbability.variance P
      (fun a => ∑ i, ![1 / 4, 3 / 4] i * X i a) = 13 / 64 ∧
    ∀ w : Fin 2 → ℝ, ∑ i, w i = 1 →
      MathlibExt.Probability.FiniteProbability.variance P (fun a => (∑ i, X i a) / 2) ≤
        MathlibExt.Probability.FiniteProbability.variance P (fun a => ∑ i, w i * X i a) := by
  intro P X
  have hs : ∀ i, MathlibExt.Probability.FiniteProbability.variance P (X i) = 1 / 4 := by
    intro i
    fin_cases i <;>
    · simp [P, X, MathlibExt.Probability.FiniteProbability.variance,
        MathlibExt.Probability.FiniteProbability.expectation, Fin.sum_univ_four]
      norm_num
  have hκ : ∀ i j, i ≠ j →
      MathlibExt.Probability.FiniteProbability.covariance P (X i) (X j) = 1 / 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [P, X, MathlibExt.Probability.FiniteProbability.covariance,
        MathlibExt.Probability.FiniteProbability.expectation, Fin.sum_univ_four] <;>
      norm_num
  obtain ⟨h1, h2, h3⟩ := variance_weighted_mean P X hs hκ
  have h := h2 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · rw [h]
    norm_num
  · rw [h1 _ (by simp [Fin.sum_univ_two]; norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  · have h' := h3 (by norm_num) w hw
    simp only [Nat.cast_ofNat] at h'
    exact h'

end CommonVerdictJuryTests
