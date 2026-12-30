/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.Categorical

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Pseudo-counts from a density model

A density model gives an event the probability `ρ`, and the probability `ρ'` after it has
observed the event once more (the recoding probability). When `ρ < ρ' < 1`, the two equations
`ρ = N / n` and `ρ' = (N + 1) / (n + 1)` have exactly one real solution with `n ≠ 0` and
`n ≠ -1`: the pseudo-count `N = ρ (1 - ρ') / (ρ' - ρ)` of the event and the total
`n = (1 - ρ') / (ρ' - ρ)`. The pseudo-count is nonnegative, the total is positive, and when
`ρ > 0` the pseudo-count is at most `1 / (exp PG - 1)`, where `PG = log ρ' - log ρ` is the
prediction gain.

For the Dirichlet MAP estimate of a categorical distribution, `mapEstimate conc n`, these
pseudo-counts are the Dirichlet pseudo-count `n a + conc a - 1` of the category and the total
`∑ b, (n b + conc b - 1)`. With Laplace smoothing the pseudo-count is `n a + 1`, and with
maximum likelihood it is the count `n a`.

## Main statements

* `recoding`: the unique solution of the recoding equations, its signs and the prediction-gain
  bound.
* `recoding_mapEstimate`: the pseudo-counts of the Dirichlet MAP estimate.
* `recoding_laplace`, `recoding_mle` (undocumented): Laplace smoothing and maximum likelihood.

## Implementation notes

The recoding equations are linear in `N` and `n` once the denominators are cleared:
`N = ρ n` and `N + 1 = ρ' (n + 1)`. For the Dirichlet MAP estimate with total pseudo-count `T`
and pseudo-count `p` of the category, `ρ = p / T` and `ρ' = (p + 1) / (T + 1)`, so
`ρ' - ρ = (T - p) / (T (T + 1))` and `1 - ρ' = (T - p) / (T + 1)`. The new counts are
`Function.update n a (n a + 1)`.

## References

* M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul, D. Saxton and R. Munos, *Unifying
  Count-Based Exploration and Intrinsic Motivation*, NeurIPS 2016 (not read; unverified), as
  background for pseudo-counts.
-/

@[expose] public section

namespace Cslib.MachineLearning.PseudoCount

open Finset Real Convexity Categorical

/-! ### The recoding equations -/

/-- **Pseudo-counts from a density model.** Let a density model give an event the probability
$\rho$, and the probability $\rho'$ after one more observation of the event, with
$0 \le \rho < \rho' < 1$, and let

$$\hat N = \frac{\rho\,(1 - \rho')}{\rho' - \rho}, \qquad
  \hat n = \frac{1 - \rho'}{\rho' - \rho}.$$

Then:

1. $(\hat N, \hat n)$ is the only pair of real numbers $(N, n)$ with $n \ne 0$ and $n \ne -1$
   such that $\rho = N / n$ and $\rho' = (N + 1)/(n + 1)$; $\hat N$ is the pseudo-count of the
   event and $\hat n$ the pseudo-count total;
2. $\hat N \ge 0$ and $\hat n > 0$;
3. if $\rho > 0$, then $\hat N \le 1/(e^{\mathrm{PG}} - 1)$, where
   $\mathrm{PG} = \log \rho' - \log \rho$ is the prediction gain and $\log$ is the natural
   logarithm.

Source: derived here. Background: M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul,
D. Saxton and R. Munos, *Unifying Count-Based Exploration and Intrinsic Motivation*, NeurIPS 2016
(not read; unverified). -/
theorem recoding {ρ ρ' : ℝ} (hρ0 : 0 ≤ ρ) (hρρ' : ρ < ρ') (hρ'1 : ρ' < 1) :
    (∀ N n : ℝ, n ≠ 0 → n ≠ -1 →
      (ρ = N / n ∧ ρ' = (N + 1) / (n + 1) ↔
        N = ρ * (1 - ρ') / (ρ' - ρ) ∧ n = (1 - ρ') / (ρ' - ρ))) ∧
    0 ≤ ρ * (1 - ρ') / (ρ' - ρ) ∧ 0 < (1 - ρ') / (ρ' - ρ) ∧
    (0 < ρ → ρ * (1 - ρ') / (ρ' - ρ) ≤ 1 / (exp (log ρ' - log ρ) - 1)) := by
  have hd : 0 < ρ' - ρ := sub_pos.2 hρρ'
  have h1 : 0 < 1 - ρ' := sub_pos.2 hρ'1
  refine ⟨fun N n hn hn1 => ?_, by positivity, by positivity, fun hρ => ?_⟩
  · have hn1' : n + 1 ≠ 0 := fun h => hn1 (by linarith)
    constructor
    · rintro ⟨hN, hN1⟩
      have hN' : N = ρ * n := by rw [hN, div_mul_cancel₀ _ hn]
      have hN1' : N + 1 = ρ' * (n + 1) := by rw [hN1, div_mul_cancel₀ _ hn1']
      have hn' : n * (ρ' - ρ) = 1 - ρ' := by linear_combination hN' - hN1'
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff hd.ne', hN', mul_assoc, hn']
      · rw [eq_div_iff hd.ne', hn']
    · rintro ⟨hN, hn'⟩
      refine ⟨?_, ?_⟩
      · rw [eq_div_iff hn, hN, hn']
        field_simp
      · rw [eq_div_iff hn1', hN, hn']
        field_simp
        ring
  · have hρ' : 0 < ρ' := hρ.trans hρρ'
    rw [exp_sub, exp_log hρ', exp_log hρ,
      show 1 / (ρ' / ρ - 1) = ρ / (ρ' - ρ) by field_simp]
    gcongr
    nlinarith

/-! ### The Dirichlet MAP estimate -/

variable {α : Type*} [Fintype α]

-- The MAP estimate is the normalized pseudo-counts when their total is positive.
private theorem mapEstimate_weights [Nonempty α] {conc : α → ℝ} (hconc : ∀ a, 1 ≤ conc a)
    (n : α → ℕ) (hpos : 0 < ∑ b, ((n b : ℝ) + conc b - 1)) (a : α) :
    (mapEstimate conc hconc n).weights a =
      ((n a : ℝ) + conc a - 1) / ∑ b, ((n b : ℝ) + conc b - 1) := by
  rw [mapEstimate, StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hpos]

-- One more count of `a` raises the total pseudo-count by one.
private theorem sum_update_pseudoCount [DecidableEq α] (conc : α → ℝ) (n : α → ℕ) (a : α) :
    ∑ b, (((Function.update n a (n a + 1) b : ℕ) : ℝ) + conc b - 1) =
      ∑ b, ((n b : ℝ) + conc b - 1) + 1 := by
  have h : ∀ b, (((Function.update n a (n a + 1) b : ℕ) : ℝ) + conc b - 1) =
      ((n b : ℝ) + conc b - 1) + if b = a then 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb
      simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      ring
    · simp [hb]
  rw [sum_congr rfl fun b _ => h b, sum_add_distrib, sum_ite_eq' univ a]
  simp

/-- **Pseudo-counts of the Dirichlet MAP estimate.** Let $\alpha$ be a finite nonempty set of
categories, $c_b \ge 1$ the concentrations of a Dirichlet prior, $n : \alpha \to \mathbb{N}$ the
observed counts and $a$ a category. Let $\rho$ be the probability of $a$ under the maximum a
posteriori estimate, the normalization of the pseudo-counts $n(b) + c_b - 1$, and $\rho'$ its
probability under the same estimate after the count of $a$ is raised by one. Let
$T = \sum_b \bigl(n(b) + c_b - 1\bigr)$ be the total pseudo-count, and suppose that
$n(a) + c_a - 1 < T$. Then $\rho < \rho' < 1$, and

$$\frac{\rho\,(1 - \rho')}{\rho' - \rho} = n(a) + c_a - 1, \qquad
  \frac{1 - \rho'}{\rho' - \rho} = T:$$

the pseudo-count and the pseudo-count total of this density model are the Dirichlet pseudo-count
of $a$ and the total pseudo-count.

Source: derived here. Background: M. G. Bellemare, S. Srinivasan, G. Ostrovski, T. Schaul,
D. Saxton and R. Munos, *Unifying Count-Based Exploration and Intrinsic Motivation*, NeurIPS 2016
(not read; unverified). -/
theorem recoding_mapEstimate [Nonempty α] [DecidableEq α] {conc : α → ℝ}
    (hconc : ∀ a, 1 ≤ conc a) (n : α → ℕ) (a : α)
    (h : (n a : ℝ) + conc a - 1 < ∑ b, ((n b : ℝ) + conc b - 1)) {ρ ρ' : ℝ}
    (hρ : ρ = (mapEstimate conc hconc n).weights a)
    (hρ' : ρ' = (mapEstimate conc hconc (Function.update n a (n a + 1))).weights a) :
    ρ < ρ' ∧ ρ' < 1 ∧ ρ * (1 - ρ') / (ρ' - ρ) = (n a : ℝ) + conc a - 1 ∧
      (1 - ρ') / (ρ' - ρ) = ∑ b, ((n b : ℝ) + conc b - 1) := by
  set p : ℝ := (n a : ℝ) + conc a - 1 with hp_def
  set T : ℝ := ∑ b, ((n b : ℝ) + conc b - 1) with hT_def
  have hp : 0 ≤ p := pseudoCount_nonneg hconc n a
  have hT : 0 < T := hp.trans_lt h
  have hTp : 0 < T - p := sub_pos.2 h
  have hρv : ρ = p / T := by rw [hρ, mapEstimate_weights hconc n hT]
  have hρ'v : ρ' = (p + 1) / (T + 1) := by
    rw [hρ', mapEstimate_weights hconc _ (by rw [sum_update_pseudoCount]; linarith),
      sum_update_pseudoCount, Function.update_self, hp_def]
    push_cast
    ring
  have e1 : ρ' - ρ = (T - p) / (T * (T + 1)) := by
    rw [hρ'v, hρv]
    field_simp
    ring
  have e2 : 1 - ρ' = (T - p) / (T + 1) := by
    rw [hρ'v]
    field_simp
    ring
  refine ⟨sub_pos.1 (by rw [e1]; positivity), sub_pos.1 (by rw [e2]; positivity), ?_, ?_⟩
  · rw [e1, e2, hρv]
    field_simp
  · rw [e1, e2]
    field_simp

-- Laplace smoothing (all concentrations `2`) with at least two categories: the pseudo-count is
-- `n a + 1` and the total is the number of observations plus the number of categories.
theorem recoding_laplace [Nonempty α] [DecidableEq α] (hcard : 1 < Fintype.card α) (n : α → ℕ)
    (a : α) {ρ ρ' : ℝ} (hρ : ρ = (laplace n).weights a)
    (hρ' : ρ' = (laplace (Function.update n a (n a + 1))).weights a) :
    ρ * (1 - ρ') / (ρ' - ρ) = (n a : ℝ) + 1 ∧
      (1 - ρ') / (ρ' - ρ) = ((∑ b, n b : ℕ) : ℝ) + Fintype.card α := by
  obtain ⟨b₀, hb₀⟩ := Fintype.exists_ne_of_one_lt_card hcard a
  have hsub : ∑ b ∈ {a, b₀}, ((n b : ℝ) + 2 - 1) ≤ ∑ b, ((n b : ℝ) + 2 - 1) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by
      linarith [(Nat.cast_nonneg (n b) : (0 : ℝ) ≤ n b)]
  rw [sum_pair hb₀.symm] at hsub
  have h : (n a : ℝ) + 2 - 1 < ∑ b, ((n b : ℝ) + 2 - 1) := by
    linarith [(Nat.cast_nonneg (n b₀) : (0 : ℝ) ≤ n b₀)]
  obtain ⟨-, -, hN, hn⟩ := recoding_mapEstimate (conc := fun _ => 2) (fun _ => by norm_num) n a h
    hρ hρ'
  refine ⟨by rw [hN]; ring, ?_⟩
  rw [hn, Nat.cast_sum, card_univ.symm, cast_card, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

-- Maximum likelihood: when another category has been observed, the pseudo-count is the count
-- `n a` and the total is the number of observations.
theorem recoding_mle [Nonempty α] [DecidableEq α] (n : α → ℕ) (a : α) (h : n a < ∑ b, n b)
    {ρ ρ' : ℝ} (hρ : ρ = (mle n).weights a)
    (hρ' : ρ' = (mle (Function.update n a (n a + 1))).weights a) :
    ρ * (1 - ρ') / (ρ' - ρ) = n a ∧ (1 - ρ') / (ρ' - ρ) = ((∑ b, n b : ℕ) : ℝ) := by
  have hconc : ∀ _ : α, (1 : ℝ) ≤ 1 := fun _ => le_rfl
  have hsum : ∀ m : α → ℕ, ∑ b, ((m b : ℝ) + 1 - 1) = ((∑ b, m b : ℕ) : ℝ) := fun m => by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hmle : ∀ m : α → ℕ, 0 < ∑ b, m b →
      (mle m).weights a = (mapEstimate (fun _ => 1) hconc m).weights a := fun m hm => by
    rw [mle_apply hm, mapEstimate_weights hconc m (by rw [hsum]; exact_mod_cast hm), hsum]
    push_cast
    ring
  have hpos : 0 < ∑ b, n b := lt_of_le_of_lt (Nat.zero_le _) h
  have hpos' : 0 < ∑ b, Function.update n a (n a + 1) b := by
    refine lt_of_lt_of_le (Nat.succ_pos (n a)) ?_
    have := single_le_sum (f := Function.update n a (n a + 1)) (fun _ _ => Nat.zero_le _)
      (mem_univ a)
    simpa using this
  have h' : (n a : ℝ) + 1 - 1 < ∑ b, ((n b : ℝ) + 1 - 1) := by
    rw [hsum, add_sub_cancel_right]
    exact_mod_cast h
  obtain ⟨-, -, hN, hn⟩ := recoding_mapEstimate hconc n a h' (hρ.trans (hmle n hpos))
    (hρ'.trans (hmle _ hpos'))
  exact ⟨by rw [hN]; ring, by rw [hn, hsum]⟩

end Cslib.MachineLearning.PseudoCount
