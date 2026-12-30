/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinnedAverages
import Mathlib.Tactic.NormNum

/-!
# Tests for thinned averages

* For the alternating sequence $X_t = (-1)^t Z$, with covariances
  $\operatorname{Var} Z \cdot (-1)^{|s - t|}$, keeping every term: $n^2$ times the variance of the
  mean of $n$ terms is $\operatorname{Var} Z \cdot (1 - (-1)^n)/2$, that is $\operatorname{Var} Z$
  for $n$ odd and $0$ for $n$ even.
* For the same sequence, keeping every second term gives a mean of variance $\operatorname{Var} Z$,
  while the mean of all $2n$ terms has variance $0$, for $n \ge 1$.
* For pairwise uncorrelated terms of variance $v$, $n$ times the variance of the mean of $n$ kept
  terms tends to $v$, for every $k \ge 1$.
* For $r = 1/2$, keeping every second term lowers the limiting variance times the cost for $c = 1/2$
  and not for $c = 1/4$, the threshold $(1 - r)^2/(2r)$.
* For $r = 9/10$, it does for $c = 1/100$, above the threshold $1/180$.
* For $r = -1/2$, it does not for any $c \ge 0$.

The examples on sequences assume a probability measure and square-integrable terms; those with $Z$
assume a square-integrable $Z$, and the third assumes that the terms are pairwise uncorrelated with
variance $v$. The second assumes $n \ge 1$ and the third $k \ge 1$. The example with $r = -1/2$
assumes $c \ge 0$; every other hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory Finset Filter MathlibExt.Probability
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The sign of a product of powers of -1 depends only on the distance of the exponents.
private lemma neg_one_pow_mul_eq (s t : ℕ) :
    (-1 : ℝ) ^ s * (-1) ^ t = (-1) ^ Nat.dist s t := by
  rcases le_total s t with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← pow_add,
      ← two_mul, pow_mul]
    norm_num
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left, pow_add, mul_comm,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

-- The alternating sequence of terms `(-1) ^ t * Z` has covariances `Var Z * (-1) ^ |s - t|`.
omit [IsProbabilityMeasure P] in
private lemma cov_alternating {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (s t : ℕ) :
    cov[fun ω => (-1 : ℝ) ^ s * Z ω, fun ω => (-1 : ℝ) ^ t * Z ω; P] =
      Var[Z; P] * (-1) ^ Nat.dist s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self hZ.aemeasurable,
    ← neg_one_pow_mul_eq]
  ring

-- With k = 1, n² times the variance of the mean of n alternating terms is Var Z for n odd and 0
-- for n even.
example {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (n : ℕ) :
    (n : ℝ) ^ 2 * Var[(fun ω => (∑ i ∈ range n, (-1 : ℝ) ^ i * Z ω) / n); P] =
      Var[Z; P] * (1 - (-1) ^ n) / 2 := by
  have h := (variance_thinned_mean_geometric (X := fun t ω => (-1 : ℝ) ^ t * Z ω)
    (fun t => hZ.const_mul _) (cov_alternating hZ) 1).2.1 (by norm_num) n
  simp only [one_mul, pow_one] at h
  rw [h]
  ring

-- With k = 2 every kept term is Z, so the thinned mean has variance Var Z, while the mean of all
-- 2n terms is 0 and has variance 0.
example {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {n : ℕ} (hn : 1 ≤ n) :
    Var[(fun ω => (∑ t ∈ range (2 * n), (-1 : ℝ) ^ t * Z ω) / (2 * n : ℕ)); P] = 0 ∧
      Var[(fun ω => (∑ i ∈ range n, (-1 : ℝ) ^ (2 * i) * Z ω) / n); P] = Var[Z; P] := by
  have hg := variance_thinned_mean_geometric (X := fun t ω => (-1 : ℝ) ^ t * Z ω)
    (fun t => hZ.const_mul _) (cov_alternating hZ)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  constructor
  · have h := (hg 1).2.1 (by norm_num) (2 * n)
    simp only [one_mul, pow_one] at h
    rw [pow_mul] at h
    norm_num at h
    push_cast
    exact h.resolve_left (by positivity)
  · have h := (hg 2).1 n
    have hs : ∑ i, ∑ j, Matrix.kacMurdockSzego n ((-1 : ℝ) ^ 2) i j = (n : ℝ) ^ 2 := by
      simp [Matrix.kacMurdockSzego]
      ring
    rw [hs] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hn0) (by rw [h]; ring)

-- Pairwise uncorrelated terms of variance v: n times the variance of the mean of the kept terms
-- tends to v, for every k ≥ 1.
example {X : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) {v : ℝ} (hv : ∀ t, Var[X t; P] = v)
    (h0 : ∀ s t, s ≠ t → cov[X s, X t; P] = 0) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[(fun ω => (∑ i ∈ range n, X (k * i) ω) / n); P])
      atTop (𝓝 v) := by
  have hcov : ∀ s t, cov[X s, X t; P] = v * (0 : ℝ) ^ Nat.dist s t := by
    intro s t
    by_cases h : s = t
    · subst h
      rw [Nat.dist_self, pow_zero, mul_one, covariance_self (hX s).aemeasurable, hv]
    · rw [h0 s t h, zero_pow fun h' => h (Nat.eq_of_dist_eq_zero h'), mul_zero]
  have := (variance_thinned_mean_geometric hX hcov k).2.2 (by norm_num) hk
  simpa [zero_pow (by omega : k ≠ 0)] using this

-- For r = 1/2, keeping every second term pays for the cost c = 1/2.
example : (2 + 1 / 2 : ℝ) * ((1 + (1 / 2) ^ 2) / (1 - (1 / 2) ^ 2)) <
    (1 + 1 / 2) * ((1 + 1 / 2) / (1 - 1 / 2)) :=
  ((thinning_cost (c := 1 / 2) (by norm_num)).1 (by norm_num) (by norm_num)).2 (by norm_num)

-- For r = 1/2 and the cost c = 1/4, at the threshold, it does not.
example : ¬ (2 + 1 / 4 : ℝ) * ((1 + (1 / 2) ^ 2) / (1 - (1 / 2) ^ 2)) <
    (1 + 1 / 4) * ((1 + 1 / 2) / (1 - 1 / 2)) := fun h => by
  have := ((thinning_cost (c := 1 / 4) (by norm_num)).1 (by norm_num) (by norm_num)).1 h
  norm_num at this

-- For r = 9/10, it pays already for the cost c = 1/100.
example : (2 + 1 / 100 : ℝ) * ((1 + (9 / 10) ^ 2) / (1 - (9 / 10) ^ 2)) <
    (1 + 1 / 100) * ((1 + 9 / 10) / (1 - 9 / 10)) :=
  ((thinning_cost (c := 1 / 100) (by norm_num)).1 (by norm_num) (by norm_num)).2 (by norm_num)

-- For r = -1/2, it never pays.
example {c : ℝ} (hc : 0 ≤ c) : (1 + c) * ((1 + -1 / 2) / (1 - -1 / 2)) ≤
    (2 + c) * ((1 + (-1 / 2) ^ 2) / (1 - (-1 / 2) ^ 2)) :=
  (thinning_cost hc).2.1 (by norm_num) (by norm_num)
