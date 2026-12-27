/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ProperScoring
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Spherical scores and distances between normalized forecasts

The normalization is Euclidean, not the total probability or the maximum coordinate. The
unit-sum constraint fixes the scale of a probability forecast, so that equal directions imply
identical reports.

Sources: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 16.6, p. 298, asks for propriety of the normed
score in the open-simplex framework of Definition 16.3.3, p. 294.
T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*, J.
Amer. Statist. Assoc. 102 (2007), 359–378, Section 3.1 and Example 2, pp. 362–363, for strict
propriety on the closed simplex, the truthful reward and the expected-score loss
(not read; unverified). The squared-distance form of the loss and its extremal cases are proved
here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SphericalForecast

open ProperScoring Regret

variable {X : Type*} [Fintype X]

private noncomputable abbrev radius (q : X → ℝ) := Real.sqrt (∑ i, q i ^ 2)

/-- **Spherical reward for a finite probability forecast.**
For a report $q$ on a finite outcome set and observed outcome $i$, the reward is $q_i/\|q\|_2$,
where $\|q\|_2$ is the square root of the sum of squared coordinates. Reports may have zero
coordinates but must have total mass one; the zero vector is not a forecast.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.6, p. 298, gives the score and asks for propriety. Definition
16.3.3, p. 294, uses positive reports. The formula is used here also for simplex boundary points. -/
noncomputable def score : ScoringRule X := fun q i => q i / Real.sqrt (∑ j, q j ^ 2)

private theorem rad_sq (p : X → ℝ) : radius p ^ 2 = ∑ i, p i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem bounds (p : X → ℝ) (hp : IsSimplex p) : 0 < radius p ∧ radius p ≤ 1 := by
  obtain ⟨hn, hs⟩ := (isSimplex_iff p).mp hp
  constructor
  · apply Real.sqrt_pos.mpr; by_contra! hz
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p i))).mp
      (le_antisymm hz (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hall (i : X) : p i = 0 := sq_eq_zero_iff.mp (he i (Finset.mem_univ i))
    simp [hall] at hs
  · apply Real.sqrt_le_one.mpr
    simpa [hs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => hn i)

private theorem unit_sq (p : X → ℝ) (hp : IsSimplex p) : ∑ i, score p i ^ 2 = 1 := by
  have hr := (bounds p hp).1.ne'
  simp only [score, div_pow, ← Finset.sum_div]; change (∑ i, p i ^ 2) / radius p ^ 2 = 1
  rw [← rad_sq p, div_self (pow_ne_zero _ hr)]

private theorem recover {p q : X → ℝ} (hp : IsSimplex p) (hq : IsSimplex q)
    (he : ∀ i, score p i = score q i) : p = q := by
  have posQ := (bounds q hq).1.ne'
  have h : (∑ i, p i / radius p) = ∑ i, q i / radius q := Finset.sum_congr rfl (fun i _ => he i)
  simp only [← Finset.sum_div, ((isSimplex_iff _).mp hp).2,
    ((isSimplex_iff _).mp hq).2, one_div, inv_inj] at h
  funext i; have hi := he i; change p i / radius p = q i / radius q at hi
  change radius p = radius q at h; rw [h] at hi; exact (div_left_inj₀ posQ).mp hi

/-- **Expected spherical score and exact chord-distance regret.**
For finite probability distributions $p,q$, the expected reward of report $q$ under belief
$p$ is $\sum_i p_i q_i/\|q\|_2$; truth earns $\|p\|_2$. Thus the expected loss from reporting
$q$ is $\|p\|_2/2$ times the sum of squared coordinate differences between $p/\|p\|_2$ and
$q/\|q\|_2$. The norm is Euclidean. Coordinates may vanish; both norms are positive because
each distribution sums to one.

Sources: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.6, p. 298, asks for propriety, not a formula for regret.
T. Gneiting and A. E. Raftery, *Strictly proper scoring rules, prediction, and estimation*, J.
Amer. Statist. Assoc. 102 (2007), 359–378, Section 3.1 and Example 2, pp. 362–363, for the
truthful reward and the loss (not read; unverified). The rewriting of the loss as a squared
distance between the normalized vectors is proved here. -/
theorem expected_and_regret (p q : X → ℝ) (hp : IsSimplex p) (hq : IsSimplex q) :
    expectedScore X score p q = (∑ i, p i * q i) / Real.sqrt (∑ i, q i ^ 2) ∧
    expectedScore X score p p = Real.sqrt (∑ i, p i ^ 2) ∧
    expectedScore X score p p - expectedScore X score p q =
      (Real.sqrt (∑ i, p i ^ 2) / 2) * ∑ i, (score p i - score q i) ^ 2 := by
  have inner (r : X → ℝ) : expectedScore X score p r = (∑ i, p i * r i) / radius r := by
    simp only [expectedScore, score, ← mul_div_assoc, ← Finset.sum_div]
  have ht : expectedScore X score p p = radius p := by
    rw [inner]; simp_rw [← pow_two]; rw [← rad_sq]; field_simp [(bounds p hp).1.ne']
  have cross : radius p * (∑ i, score p i * score q i) = expectedScore X score p q := by
    rw [Finset.mul_sum, expectedScore]; apply Finset.sum_congr rfl; intro i _
    change radius p * (p i / radius p * _) = _; field_simp [(bounds p hp).1.ne']
  have expand : (∑ i, (score p i - score q i) ^ 2) =
      1 + 1 - 2 * ∑ i, score p i * score q i := by
    calc
      _ = (∑ i, score p i ^ 2) + (∑ i, score q i ^ 2) - 2 * ∑ i, score p i * score q i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [unit_sq p hp, unit_sq q hq]
  refine ⟨inner _, ht, ?_⟩; rw [ht, expand, ← cross]; ring

/-- **The spherical rule is strictly proper on the closed simplex.**
On any finite outcome set, every probability distribution $p$ uniquely maximizes its expected
spherical reward by reporting $p$ itself. The comparison allows every nonnegative unit-sum
report, even one assigning zero mass to possible outcomes. The reward for outcome $i$ is
$q_i/\|q\|_2$. Although rescaling a vector preserves its direction, a probability report has
fixed total mass, so a different report cannot tie the truthful one.

Sources: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.6, p. 298, asks to establish propriety in the setting of
Definition 16.3.3, p. 294. T. Gneiting and A. E. Raftery, *Strictly proper scoring rules,
prediction, and estimation*, J. Amer. Statist. Assoc. 102 (2007), 359–378, Section 3.1 and
Example 2, pp. 362–363, for strict propriety on the closed simplex (not read; unverified). -/
theorem strictlyProper : IsStrictlyProper X score := by
  constructor
  · intro p q hp hq; have h := (expected_and_regret p q hp hq).2.2
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (score p i - score q i))
    linarith only [h, mul_nonneg (half_pos (bounds p hp).1).le hs]
  · intro p q hp hq h; have hr := (expected_and_regret p q hp hq).2.2; rw [h, sub_self] at hr
    have hz := (mul_eq_zero.mp hr.symm).resolve_left (half_pos (bounds p hp).1).ne'
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (score p i - score q i))).mp hz
    apply Eq.symm; apply recover hp hq; intro i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (each i (Finset.mem_univ i)))

private theorem radius_one_iff (q : X → ℝ) (hq : IsSimplex q) : radius q = 1 ↔ ∃ j, q j = 1 := by
  obtain ⟨hn, hs⟩ := (isSimplex_iff _).mp hq
  have onlyOne (i : X) : q i ≤ 1 := by
    simpa [hs] using Finset.single_le_sum (f := q) (fun j _ => hn j) (Finset.mem_univ i)
  constructor
  · intro he
    have hz : (∑ i, (q i - q i ^ 2)) = 0 := by
      rw [Finset.sum_sub_distrib, hs, ← rad_sq, he]; norm_num
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      show 0 ≤ q i - q i ^ 2 by
        nlinarith only [mul_nonneg (hn i) (sub_nonneg.mpr (onlyOne i))])).mp hz
    by_contra! hall
    have allZero (i : X) : q i = 0 := by
      have prod : q i * (1 - q i) = 0 := by linarith [h i (Finset.mem_univ i)]
      exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr (Ne.symm (hall i)))
    simp [allZero] at hs
  · rintro ⟨i, hi⟩
    have lo := Finset.single_le_sum (f := fun j => q j ^ 2) (fun j _ => sq_nonneg (q j))
      (Finset.mem_univ i)
    rw [hi, ← rad_sq] at lo; nlinarith [Real.sqrt_nonneg (∑ j, q j ^ 2), (bounds q hq).2]

/-- **The least expected spherical reward and every report attaining it.**
Fix a finite belief $p$ and a least likely outcome $k$. The smallest expected spherical reward
among all probability reports is $p_k$, attained by predicting $k$ with certainty. A report
$q$ attains it exactly when it gives positive mass only to outcomes minimizing $p$ and
either $p_k=0$ or $q$ is a point mass. Thus if $p$ has any impossible outcomes, every report
concentrated on those outcomes earns zero. If $p$ is positive everywhere, mixing several
minimizing outcomes cannot attain the minimum, even when they are tied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 16.6, p. 298, asks for propriety, not for minimization. The sharp
lower bound, the attaining report and all equality cases on the closed simplex are proved here. -/
theorem least_reward (p : X → ℝ) (hp : IsSimplex p) (k : X) (hk : ∀ i, p k ≤ p i) :
    IsLeast {w | ∃ q, IsSimplex q ∧ w = expectedScore X score p q} (p k) ∧
    ∀ q : X → ℝ, IsSimplex q → (expectedScore X score p q = p k ↔
      (∀ i, 0 < q i → p i = p k) ∧ (p k = 0 ∨ ∃ j, q j = 1)) := by
  classical
  have hpk := ((isSimplex_iff _).mp hp).1 k
  have estimate (q : X → ℝ) (hq : IsSimplex q) : p k ≤ expectedScore X score p q ∧
      (expectedScore X score p q = p k ↔
        (∀ i, 0 < q i → p i = p k) ∧ (p k = 0 ∨ ∃ j, q j = 1)) := by
    obtain ⟨hn, hs⟩ := (isSimplex_iff _).mp hq
    obtain ⟨hr, hle⟩ := bounds q hq
    let dot := ∑ i, p i * q i
    have sum : (∑ i, (p i - p k) * q i) = dot - p k := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one, dot]
    have term (i : X) := mul_nonneg (sub_nonneg.mpr (hk i)) (hn i)
    have h₁ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => term i); rw [sum] at h₁
    have h₂ := mul_nonneg hpk (sub_nonneg.mpr hle)
    have eq : expectedScore X score p q = dot / radius q := (expected_and_regret p q hp hq).1
    rw [eq]; refine ⟨(le_div_iff₀ hr).mpr (by linarith), ?_⟩
    rw [div_eq_iff hr.ne']; constructor
    · intro h
      have hd : dot = p k := by linarith
      have hz : p k * (1 - radius q) = 0 := by linarith
      have zsum : (∑ i, (p i - p k) * q i) = 0 := by rw [sum, hd, sub_self]
      have each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term i)).mp zsum
      constructor
      · intro i hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp (each i (Finset.mem_univ i))).resolve_right hi.ne')
      · exact (mul_eq_zero.mp hz).imp_right fun h =>
          (radius_one_iff q hq).mp (sub_eq_zero.mp h).symm
    · rintro ⟨h, hc⟩
      have hzero (i : X) : (p i - p k) * q i = 0 := by
        rcases (hn i).eq_or_lt with h' | h'
        · rw [← h', mul_zero]
        · rw [h i h', sub_self, zero_mul]
      simp only [hzero, Finset.sum_const_zero] at sum
      rcases hc with he | he
      · rw [he, zero_mul]; linarith
      · rw [(radius_one_iff q hq).mpr he, mul_one]; linarith
  refine ⟨⟨?_, ?_⟩, fun q hq => (estimate q hq).2⟩
  · let q : X → ℝ := fun i => if i = k then 1 else 0
    have hq : IsSimplex q := (isSimplex_iff _).mpr
      ⟨fun i => by dsimp [q]; split <;> norm_num, by simp [q]⟩
    refine ⟨q, hq, ((estimate q hq).2.mpr ⟨fun i h => ?_, Or.inr ⟨k, by simp [q]⟩⟩).symm⟩
    by_contra hn; have hne : i ≠ k := fun h => hn (congrArg p h); simp [q, hne] at h
  · rintro w ⟨q, hq, rfl⟩; exact (estimate q hq).1

end MathlibExt.GameTheory.SphericalForecast
