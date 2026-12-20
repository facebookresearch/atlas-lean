/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NeymanPearsonExactSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InformationTheory

open Finset

/-- **Longest vertical chord of the randomized testing region.**
Write `S r u` for the
acceptance probability of test `u` under law `r`. The maximum difference in acceptance
under `q` between tests agreeing under `p` is the minimum of `∑ x, |q x - c * p x|`.
Complementary tests attain the maximum at null acceptance `1/2`. The threshold `k`
produced here is nonnegative, minimizes `∑ x, |q x - c * p x|` and has at most half the
null mass strictly on either side of it. These comparisons do not divide by a null mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author
edition of August 16, 2024, Definition 14.1, (14.2), p. 278, defines the testing region.
Exercise III.7(a), p. 330, asks about its longest vertical segment. The minimum formula
and midpoint attainment are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem testing_region_vertical_width {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let S := fun (r : X → ℝ) (u : X → Set.Icc (0 : ℝ) 1) =>
      ∑ x, (u x).val * r x
    let D := fun c : ℝ => ∑ x, |q x - c * p x|
    ∃ (k : ℝ) (t v : X → Set.Icc (0 : ℝ) 1),
      0 ≤ k ∧ (∀ x, (v x).val = 1 - (t x).val) ∧
      S p t = 1 / 2 ∧ S p v = 1 / 2 ∧ S q t - S q v = D k ∧
      (∀ a b, S p a = S p b → |S q a - S q b| ≤ D k) ∧
      (∀ c, D k ≤ D c) ∧
      (∑ x, if k * p x < q x then p x else 0) ≤ 1 / 2 ∧
      (∑ x, if q x < k * p x then p x else 0) ≤ 1 / 2 := by
  classical
  intro S D
  obtain ⟨k, hk, _, _, t, high, low, _, ht, _⟩ :=
    MathlibExt.Probability.Statistics.NeymanPearson.exists_exact_size_most_powerful_finite
      p q hp hq pn qn (1 / 2) (by norm_num) (by norm_num)
  let v (x : X) : Set.Icc (0 : ℝ) 1 :=
    ⟨1 - (t x).val, sub_nonneg.mpr (t x).property.2,
      sub_le_self _ (t x).property.1⟩
  have hv : S p v = 1 / 2 := by
    change (∑ x, (1 - (t x).val) * p x) = 1 / 2
    norm_num [sub_mul, sum_sub_distrib, pn, ht]
  have same : S p t = S p v := ht.trans hv.symm
  -- Subtracting any multiple of p leaves a vertical chord unchanged.
  have centered (a b : X → Set.Icc (0 : ℝ) 1) (h : S p a = S p b) (c : ℝ) :
      S q a - S q b = ∑ x, ((a x).val - (b x).val) * (q x - c * p x) := by
    have atom (x : X) :
        ((a x).val - (b x).val) * (q x - c * p x) =
          ((a x).val * q x - (b x).val * q x) -
            c * ((a x).val * p x - (b x).val * p x) := by ring
    calc
      S q a - S q b = (S q a - S q b) - c * (S p a - S p b) := by rw [h]; ring
      _ = _ := by
        rw [sum_congr rfl (fun x _ => atom x)]
        simp only [S, sum_sub_distrib, ← mul_sum]
  have bound (a b : X → Set.Icc (0 : ℝ) 1) (h : S p a = S p b) (c : ℝ) :
      |S q a - S q b| ≤ D c := by
    rw [centered a b h c]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    obtain ⟨ha₀, ha₁⟩ := (a x).property
    obtain ⟨hb₀, hb₁⟩ := (b x).property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Above and below the threshold the signed difference of the tests is ±1.
  -- On the randomized tie set the coefficient it multiplies is zero.
  have sat : S q t - S q v = D k := by
    rw [centered t v same k]
    apply sum_congr rfl
    intro x _
    change ((t x).val - (1 - (t x).val)) * (q x - k * p x) = |q x - k * p x|
    rcases lt_trichotomy (k * p x) (q x) with h | h | h
    · rw [high x h, abs_of_pos (sub_pos.mpr h)]
      ring
    · simp [h]
    · rw [low x h, abs_of_neg (sub_neg.mpr h)]
      ring
  refine ⟨k, t, v, hk, fun _ => rfl, ht, hv, sat, fun a b h => bound a b h k, ?_, ?_, ?_⟩
  · intro c
    calc
      D k = S q t - S q v := sat.symm
      _ ≤ |S q t - S q v| := le_abs_self _
      _ ≤ D c := bound t v same c
  · refine (sum_le_sum (g := fun x => (t x).val * p x) fun x _ => ?_).trans ht.le
    by_cases h : k * p x < q x
    · simp [h, high x h]
    · simpa only [ite_eq_right h] using mul_nonneg (t x).property.1 (hp x)
  · refine (sum_le_sum (g := fun x => (v x).val * p x) fun x _ => ?_).trans hv.le
    by_cases h : q x < k * p x
    · simp [h, v, low x h]
    · simpa only [ite_eq_right h] using mul_nonneg (v x).property.1 (hp x)

end InformationTheory
