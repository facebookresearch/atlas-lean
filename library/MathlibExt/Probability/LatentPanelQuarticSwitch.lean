/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Extremal reliability laws for a four-vote threshold

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.2.3, Theorem 2.21, p. 22. Vadhan
discusses independent repetitions and gives a concentration bound. The shared latent reliability,
its two-moment constraint, and the sharp optimizer are local. -/

@[expose] public section

namespace MathlibExt.Probability.LatentPanelQuarticSwitch

open scoped BigOperators

private def win (p : ℝ) := 4 * p ^ 3 - 3 * p ^ 4

/-- **Two reliability levels realize each nondegenerate moment pair.**
Let $0<m<1$ and $m^2<s<m$. There are two strictly separated probabilities $a<m<b$
with $0≤a$ and $b≤1$, and a mixing proportion strictly between zero and one, whose
first two moments are $m,s$. When $s<2m/3$ both sites sum to $2/3$; otherwise the
lower site vanishes and the upper one is at least $2/3$.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.2.3, Theorem 2.21, p. 22. Vadhan
bounds deviations of independent bounded trials. The support transition is proved here. -/
theorem sites {m s : ℝ} (hm : 0 < m) (hm1 : m < 1) (hv : m ^ 2 < s) (hs : s < m) :
    ∃ a b z : ℝ, 0 ≤ a ∧ a < m ∧ m < b ∧ b ≤ 1 ∧ 0 < z ∧ z < 1 ∧
      (1 - z) * a + z * b = m ∧ (1 - z) * a ^ 2 + z * b ^ 2 = s ∧
      (if s < 2 * m / 3 then a + b = 2 / 3 else a = 0 ∧ 2 / 3 ≤ b) := by
  have mix (a b : ℝ) (ham : a < m) (hmb : m < b)
      (e : s = m * (a + b) - a * b) :
      ∃ z : ℝ, 0 < z ∧ z < 1 ∧ (1 - z) * a + z * b = m ∧
        (1 - z) * a ^ 2 + z * b ^ 2 = s := by
    have hab : 0 < b - a := by linarith
    refine ⟨(m - a) / (b - a), div_pos (sub_pos.mpr ham) hab,
      (div_lt_one hab).2 (by linarith), ?_, ?_⟩
    · field_simp [ne_of_gt hab]; ring
    · rw [e]; field_simp [ne_of_gt hab]; ring
  by_cases low : s < 2 * m / 3
  · let d := Real.sqrt (s - 2 * m / 3 + 1 / 9)
    have hq : 0 ≤ s - 2 * m / 3 + 1 / 9 := by nlinarith [sq_nonneg (m - 1 / 3)]
    have sq : d ^ 2 = s - 2 * m / 3 + 1 / 9 := Real.sq_sqrt hq
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have small : d < 1 / 3 := by nlinarith
    have left : 1 / 3 - d < m := by
      by_contra! h; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 3 - m - d)
        (by linarith : 0 ≤ 1 / 3 - m + d)]
    have right : m < 1 / 3 + d := by
      by_contra! h; nlinarith [mul_nonneg (by linarith : 0 ≤ m - 1 / 3 - d)
        (by linarith : 0 ≤ m - 1 / 3 + d)]
    have form : s = m * (1 / 3 - d + (1 / 3 + d)) - (1 / 3 - d) * (1 / 3 + d) := by
      nlinarith only [sq]
    have side : (if s < 2 * m / 3 then 1 / 3 - d + (1 / 3 + d) = 2 / 3
      else 1 / 3 - d = 0 ∧ 2 / 3 ≤ 1 / 3 + d) := by rw [ite_eq_left low]; ring
    obtain ⟨z, h⟩ := mix _ _ left right form
    exact ⟨_, _, z, by linarith, left, right, by linarith, h.1, h.2.1, h.2.2.1, h.2.2.2, side⟩
  · have right : m < s / m := (lt_div_iff₀ hm).2 (by nlinarith)
    have hb : s / m ≤ 1 := (div_le_iff₀ hm).2 (by linarith)
    have form : s = m * (0 + s / m) - 0 * (s / m) := by field_simp; ring
    have side : (if s < 2 * m / 3 then 0 + s / m = 2 / 3 else (0 : ℝ) = 0 ∧ 2 / 3 ≤ s / m) := by
      rw [ite_eq_right low]; exact ⟨rfl, (le_div_iff₀ hm).2 (by linarith)⟩
    obtain ⟨z, h⟩ := mix _ _ hm right form
    exact ⟨0, _, z, le_rfl, hm, right, hb, h.1, h.2.1, h.2.2.1, h.2.2.2, side⟩

private theorem major {a b : ℝ} (side : a + b = 2 / 3 ∨ a = 0 ∧ 2 / 3 ≤ b) :
    ∃ A B C : ℝ, (∀ p : ℝ, 0 ≤ p →
      0 ≤ A * p ^ 2 + B * p + C - win p ∧
      (A * p ^ 2 + B * p + C - win p = 0 ↔ p = a ∨ p = b)) := by
  rcases side with e | ⟨rfl, hb⟩
  · refine ⟨3 * ((a + b) ^ 2 + 2 * a * b), -6 * a * b * (a + b), 3 * (a * b) ^ 2, ?_⟩
    intro p _
    have id : 3 * ((a + b)^2 + 2*a*b)*p^2 + -6*a*b*(a+b)*p + 3*(a*b)^2 - win p =
        3 * (p-a)^2 * (p-b)^2 := by unfold win; linear_combination (6*p^3) * e
    rw [id]; refine ⟨by positivity, ?_⟩; simp [mul_eq_zero, sub_eq_zero]
  · refine ⟨8*b - 9*b^2, b^2*(6*b-4), 0, ?_⟩; intro p hp
    have id : (8*b - 9*b^2)*p^2 + b^2*(6*b-4)*p + 0 - win p =
        p * (p-b)^2 * (3*p + (6*b-4)) := by unfold win; ring
    rw [id]; have hk : 0 ≤ 3*p + (6*b-4) := by linarith
    refine ⟨by positivity, ?_⟩; constructor
    · intro h; rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (by nlinarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl) <;> simp

/-- **A three-success threshold has a sharp two-site reliability law.**
In four conditionally independent trials with common success rate $p$, the probability
of at least three successes is $4p^3-3p^4$. Take two rates $0≤a<b$ and an upper-site
weight $z$. Require either $a+b=2/3$, or $a=0$ and $b≥2/3$. Among finite mixtures
with nonnegative weights summing to one and the same first two moments as this pair,
the two-site mixture maximizes the threshold probability. Equality holds precisely when
every positive-weight rate belongs to the pair.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.2.3, Theorem 2.21, p. 22. Vadhan
discusses repetition with independent coins. This constrained mixture optimum is proved here. -/
theorem optimum {I : Type*} [Fintype I] (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (h1 : ∑ i, w i = 1) {a b z : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (side : a + b = 2 / 3 ∨ a = 0 ∧ 2 / 3 ≤ b)
    (hm : ∑ i, w i * p i = (1 - z) * a + z * b)
    (hs : ∑ i, w i * p i ^ 2 = (1 - z) * a ^ 2 + z * b ^ 2) :
    let f := fun x : ℝ ↦ 4*x^3-3*x^4
    (∑ i, w i * f (p i)) ≤ (1-z)*f a + z*f b ∧
      ((∑ i, w i * f (p i)) = (1-z)*f a + z*f b ↔ ∀ i, 0 < w i → p i = a ∨ p i = b) := by
  change (∑ i, w i * win (p i)) ≤ _ ∧ ((∑ i, w i * win (p i)) = _ ↔ _)
  obtain ⟨A,B,C,hq⟩ := major side
  let g := fun x : ℝ ↦ A*x^2+B*x+C-win x
  have aa := ((hq a ha).2).2 (Or.inl rfl)
  have bb := ((hq b (ha.trans hab.le)).2).2 (Or.inr rfl)
  have hsum : ∑ i, w i * g (p i) = (1-z)*win a + z*win b - ∑ i, w i * win (p i) := by
    calc
      _ = ∑ i, (A*(w i*p i^2) + B*(w i*p i) + C*w i - w i*win (p i)) := by
        apply Finset.sum_congr rfl; intro i _; dsimp [g]; ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm, hs, h1]
        linear_combination (1-z)*aa + z*bb
  have pos (i : I) : 0 ≤ w i * g (p i) := mul_nonneg (hw i) (hq _ (hp i).1).1
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ pos i)
  change _ ≤ (1-z)*win a + z*win b ∧ (_ = (1-z)*win a + z*win b ↔ _)
  refine ⟨by linarith, ?_⟩; constructor
  · intro eq i hi
    have zero : ∑ j, w j * g (p j) = 0 := by linarith
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ pos j)).1 zero i (Finset.mem_univ i)
    exact ((hq _ (hp i).1).2).1 ((mul_eq_zero.mp each).resolve_left hi.ne')
  · intro e
    have zero : ∑ i, w i * g (p i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; rcases (hw i).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact mul_eq_zero_of_right _ (((hq _ (hp i).1).2).2 (e i h))
    linarith

end MathlibExt.Probability.LatentPanelQuarticSwitch
