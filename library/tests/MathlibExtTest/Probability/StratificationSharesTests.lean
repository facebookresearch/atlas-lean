/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StratificationShares
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for stratified sampling with chosen shares

The examples use the uniform law on the 4 points $0, 1, 2, 3$, cut into the halves $\{0, 1\}$ and
$\{2, 3\}$, each of probability $1/2$.

* For the values $0, 1, 0, 1$, with the same mean $1/2$ and the same variance $1/4$ in both
  halves, the counts $1$ and $9$ give a stratified variance $25/9$ times the plain variance
  $1/40$, and at least $10/4$ times it.
* For the same values, the proportional counts $5$ and $5$ give equal variances.
* For the values $-1, 1, -3, 3$, with mean $0$ in both halves and standard deviations $1$ and $3$,
  the counts $1$ and $3$ give $4$ times the stratified variance equal to $4$, against $5$ for $4$
  plain draws.
* For the same values, the counts $3$ and $1$ give $4$ times the stratified variance equal to
  $28/3$, and the stratified variance is larger than the plain one.
* With counts proportional to the cell probabilities, the stratified variance is at most the plain
  one; this example assumes a stratification of a probability measure, a square-integrable
  function, $n \ge 1$ and counts $k_j = n\omega_j$.

Every other hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability MathlibExt.Probability.Stratification

-- The uniform law on the 4 points 0, 1, 2, 3.
private noncomputable abbrev unif4 : Measure (Fin 4) := uniformOn Set.univ

-- The two halves {0, 1} and {2, 3}.
private def halves : Stratification unif4 (Fin 2) where
  cell j := {x | x.val / 2 = j.val}
  measurableSet_cell _ := MeasurableSet.of_discrete
  disjoint := by
    intro i j hij
    exact Set.disjoint_left.2 fun x hx hy => hij (Fin.ext (hx.symm.trans hy))
  covers := Filter.Eventually.of_forall fun x =>
    Set.mem_iUnion.2 ⟨⟨x.val / 2, by omega⟩, rfl⟩
  mass_ne_zero j := by
    rw [Ne, uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter]
    exact Set.nonempty_iff_ne_empty.1 ⟨⟨2 * j.val, by omega⟩, by simp⟩

-- The cells as finite sets.
private lemma cell_eq (j : Fin 2) :
    halves.cell j = ↑(Finset.univ.filter fun x : Fin 4 => x.val / 2 = j.val) := by
  ext x
  simp [halves]

-- Each half has probability one half.
private lemma weight_halves (j : Fin 2) : halves.weight j = 1 / 2 := by
  have hc : (Finset.univ.filter fun x : Fin 4 => x.val / 2 = j.val).card = 2 := by
    fin_cases j <;> decide
  rw [weight, Measure.real, cell_eq, uniformOn_univ, Measure.count_apply_finset, hc]
  simp [ENNReal.toReal_div]
  norm_num

-- The conditional law of a half gives each of its two points probability one half.
private lemma real_cond_singleton (j : Fin 2) (x : Fin 4) :
    (unif4[|halves.cell j]).real {x} = if x.val / 2 = j.val then 1 / 2 else 0 := by
  have hc : (Finset.univ.filter fun x : Fin 4 => x.val / 2 = j.val).card = 2 := by
    fin_cases j <;> decide
  rw [Measure.real, cond_apply (halves.measurableSet_cell j), uniformOn_univ, uniformOn_univ,
    cell_eq, Measure.count_apply_finset, hc]
  by_cases hx : x.val / 2 = j.val
  · rw [Set.inter_singleton_of_mem (by simpa using hx), Measure.count_singleton, ite_eq_left hx]
    simp [ENNReal.toReal_div]
    norm_num
  · rw [Set.inter_singleton_eq_empty.2 (by simpa using hx), ite_eq_right hx]
    simp

-- Integrals under the conditional law of a half.
private lemma integral_cond (j : Fin 2) (g : Fin 4 → ℝ) :
    ∫ x, g x ∂(unif4[|halves.cell j]) =
      (g ⟨2 * j.val, by omega⟩ + g ⟨2 * j.val + 1, by omega⟩) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [real_cond_singleton, smul_eq_mul]
  fin_cases j <;> norm_num <;> ring

-- Integrals under the uniform law on the 4 points.
private lemma integral_unif4 (g : Fin 4 → ℝ) :
    ∫ x, g x ∂unif4 = (g 0 + g 1 + g 2 + g 3) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Measure.real, uniformOn_univ]
  ring

-- A function with the same mean and variance in both halves.
private def f₁ : Fin 4 → ℝ := ![0, 1, 0, 1]

-- A function with standard deviations 1 and 3 in the two halves, and mean 0 in both.
private def f₂ : Fin 4 → ℝ := ![-1, 1, -3, 3]

private lemma f₁_mean (j : Fin 2) : (unif4[|halves.cell j])[f₁] = unif4[f₁] := by
  rw [integral_cond, integral_unif4]
  fin_cases j <;> norm_num [f₁]

private lemma f₁_var (j : Fin 2) : Var[f₁; unif4[|halves.cell j]] = 1 / 4 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_cond, integral_cond]
  fin_cases j <;> norm_num [f₁]

private lemma f₂_mean (j : Fin 2) : (unif4[|halves.cell j])[f₂] = unif4[f₂] := by
  rw [integral_cond, integral_unif4]
  fin_cases j <;> norm_num [f₂]

private lemma f₂_var : Var[f₂; unif4[|halves.cell 0]] = 1 ∧ Var[f₂; unif4[|halves.cell 1]] = 9 := by
  constructor <;>
  · rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_cond, integral_cond]
    norm_num [f₂]

private lemma f₁_var_unif : Var[f₁; unif4] = 1 / 4 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, integral_unif4, integral_unif4]
  norm_num [f₁]

private lemma sqrt_one_nine : √(1 : ℝ) = 1 ∧ √(9 : ℝ) = 3 := by
  refine ⟨Real.sqrt_one, ?_⟩
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- Two halves of the same spread with counts 1 and 9: the stratified variance is 25/9 times the
-- plain variance 1/40, at least 10/4 times it.
example :
    Var[halves.estimator f₁ ![1, 10 - 1]; halves.sampleLaw ![1, 10 - 1]] = 25 / 9 * (1 / 40) ∧
      10 / 4 * (1 / 40 : ℝ) ≤
        Var[halves.estimator f₁ ![1, 10 - 1]; halves.sampleLaw ![1, 10 - 1]] := by
  have h := variance_estimator_two_halves halves (weight_halves 0) MemLp.of_discrete f₁_mean f₁_var
    (n := 10) (by norm_num)
  rw [variance_plainMean MemLp.of_discrete (by norm_num), f₁_var_unif] at h
  refine ⟨?_, ?_⟩
  · rw [h.1]
    norm_num
  · convert h.2 using 1
    norm_num

-- Two halves of the same spread with the proportional counts 5 and 5: the two variances are equal.
example : Var[halves.estimator f₁ ![5, 5]; halves.sampleLaw ![5, 5]] =
    Var[plainMean f₁ 10; Measure.pi fun _ : Fin 10 ↦ unif4] := by
  have hk : ∀ j, 0 < (![5, 5] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j <;> simp
  have hsum : ∑ j, (![5, 5] : Fin 2 → ℕ) j = 10 := by simp [Fin.sum_univ_two]
  have h := (variance_estimator_of_equal_strata halves MemLp.of_discrete hk hsum f₁_mean
    f₁_var).2.2
  refine h.2 (Or.inr fun j => ?_)
  fin_cases j <;> simp [weight_halves] <;> norm_num

-- Standard deviations 1 and 3 with counts 1 and 3 out of 4: Neyman's allocation, with 4 times the
-- stratified variance equal to 4, against 5 for plain sampling.
example : 4 * Var[halves.estimator f₂ ![1, 3]; halves.sampleLaw ![1, 3]] = 4 ∧
    4 * Var[plainMean f₂ 4; Measure.pi fun _ : Fin 4 ↦ unif4] = 5 := by
  have hk : ∀ j, 0 < (![1, 3] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j <;> simp
  have hsum : ∑ j, (![1, 3] : Fin 2 → ℕ) j = 4 := by simp [Fin.sum_univ_two]
  have h2 := (sq_le_mul_variance_estimator halves (f := f₂) MemLp.of_discrete hk hsum).2
  have h1 := (variance_estimator_and_plainMean halves (f := f₂) MemLp.of_discrete hk hsum).2.1
  simp only [Fin.sum_univ_two, weight_halves, f₂_var.1, f₂_var.2, sqrt_one_nine.1,
    sqrt_one_nine.2, f₂_mean, sub_self] at h1 h2
  push_cast at h1 h2
  refine ⟨?_, ?_⟩
  · rw [← (h2.2 fun j => by
      fin_cases j
      · simp [f₂_var.1, sqrt_one_nine.1]; norm_num
      · simp [f₂_var.2, sqrt_one_nine.2]; norm_num)]
    norm_num
  · rw [h1]
    norm_num

-- Standard deviations 1 and 3 with the reversed counts 3 and 1: 4 times the stratified variance is
-- 28/3, and stratification is worse than plain sampling.
example : 4 * Var[halves.estimator f₂ ![3, 1]; halves.sampleLaw ![3, 1]] = 28 / 3 ∧
    ¬ Var[halves.estimator f₂ ![3, 1]; halves.sampleLaw ![3, 1]] ≤
      Var[plainMean f₂ 4; Measure.pi fun _ : Fin 4 ↦ unif4] := by
  have hk : ∀ j, 0 < (![3, 1] : Fin 2 → ℕ) j := by
    intro j
    fin_cases j <;> simp
  have hsum : ∑ j, (![3, 1] : Fin 2 → ℕ) j = 4 := by simp [Fin.sum_univ_two]
  have h := variance_estimator_and_plainMean halves (f := f₂) MemLp.of_discrete hk hsum
  simp only [Fin.sum_univ_two, weight_halves, f₂_var.1, f₂_var.2, sqrt_one_nine.1,
    sqrt_one_nine.2, f₂_mean, sub_self] at h
  push_cast at h
  refine ⟨?_, ?_⟩
  · rw [h.1]
    norm_num
  · rw [h.2.2]
    norm_num

-- With counts proportional to the cell probabilities, stratified sampling is no worse than plain
-- sampling, for every stratification and every square-integrable function.
example {α J : Type*} [MeasurableSpace α] [Fintype J] {μ : Measure α} [IsProbabilityMeasure μ]
    (S : Stratification μ J) {f : α → ℝ} (hf : MemLp f 2 μ) {k : J → ℕ} {n : ℕ} (hn : 0 < n)
    (hk : ∀ j, (k j : ℝ) = n * S.weight j) :
    Var[S.estimator f k; S.sampleLaw k] ≤ Var[plainMean f n; Measure.pi fun _ : Fin n ↦ μ] := by
  have hpos : ∀ j, 0 < k j := fun j => by
    have h : (0 : ℝ) < k j := by
      rw [hk]
      exact mul_pos (Nat.cast_pos.2 hn)
        (ENNReal.toReal_pos (S.mass_ne_zero j) (measure_ne_top _ _))
    exact_mod_cast h
  have hsum : ∑ j, k j = n := by
    have : ∑ j, (k j : ℝ) = n := by simp_rw [hk, ← Finset.mul_sum, S.sum_weights, mul_one]
    exact_mod_cast this
  have h := variance_estimator_and_plainMean S hf hpos hsum
  simp only at h
  rw [h.2.2]
  have hq : ∀ j, (k j : ℝ) / n = S.weight j := fun j => by
    rw [hk]
    field_simp
  simp only [hq]
  have hw : ∀ j, S.weight j ≠ 0 := fun j =>
    (ENNReal.toReal_pos (S.mass_ne_zero j) (measure_ne_top _ _)).ne'
  have he : ∀ j, S.weight j * √Var[f; μ[|S.cell j]] / S.weight j = √Var[f; μ[|S.cell j]] :=
    fun j => by field_simp [hw j]
  simp only [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
