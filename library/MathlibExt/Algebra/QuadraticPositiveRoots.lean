/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Positive roots of a real quadratic

For reals `a > 0`, `b` and `c`, the number of positive roots of `a t² + b t + c` is decided by the
signs of `c`, of `b` and of the discriminant `discrim a b c = b² - 4 a c`:

* if `c < 0`, the roots have opposite signs, and there is one positive root;
* if `c = 0`, the roots are `0` and `-b / a`, and there is one positive root if `b < 0` and none
  if `b ≥ 0`;
* if `c > 0`, there are two positive roots if `b < 0` and `discrim a b c > 0`, one (a double root)
  if `b < 0` and `discrim a b c = 0`, and none otherwise.

Roots are counted as distinct real numbers, with `Set.ncard`; the set of positive roots is finite
for every `a ≠ 0` (`Real.finite_setOf_pos_quadratic_eq_zero`).

## Main results

* `Real.ncard_setOf_pos_quadratic_eq_zero`.
* `Real.setOf_pos_quadratic_eq_zero_eq_pair` and `Real.setOf_pos_quadratic_eq_zero_eq_singleton`:
  the positive roots themselves, when there are two of them and when there is a double one.

## References

* L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
  replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
  114565 (preprint arXiv:2303.16558).
-/

@[expose] public section

open Set

namespace Real

-- For `a ≠ 0` and a nonnegative discriminant, the roots of `a t² + b t + c` are
-- `(-b ± √(discrim a b c)) / (2 a)`.
private theorem quadratic_eq_zero_iff_of_discrim_nonneg {a b c t : ℝ} (ha : a ≠ 0)
    (hΔ : 0 ≤ discrim a b c) :
    a * t ^ 2 + b * t + c = 0 ↔
      t = (-b + √(discrim a b c)) / (2 * a) ∨ t = (-b - √(discrim a b c)) / (2 * a) := by
  rw [← quadratic_eq_zero_iff ha (Real.mul_self_sqrt hΔ).symm t]
  constructor <;> intro h <;> linear_combination h

-- A real quadratic with negative discriminant has no real root.
private theorem quadratic_ne_zero_of_discrim_neg {a b c t : ℝ} (hΔ : discrim a b c < 0) :
    a * t ^ 2 + b * t + c ≠ 0 := by
  intro h
  have h' := discrim_eq_sq_of_quadratic_eq_zero (a := a) (b := b) (c := c) (x := t)
    (by linear_combination h)
  nlinarith [sq_nonneg (2 * a * t + b)]

-- The number of positive reals among `u` and `v`, counted once if `u = v`.
private theorem ncard_pos_pair (u v : ℝ) :
    {t : ℝ | 0 < t ∧ (t = u ∨ t = v)}.ncard =
      if 0 < u ∧ 0 < v ∧ u ≠ v then 2 else if 0 < u ∨ 0 < v then 1 else 0 := by
  by_cases hu : 0 < u <;> by_cases hv : 0 < v
  · by_cases huv : u = v
    · subst huv
      have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = u)} = {u} := by
        ext t
        simp only [or_self, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hu, h⟩⟩
      rw [h, ncard_singleton, ite_eq_right (fun h => h.2.2 rfl), ite_eq_left (Or.inl hu)]
    · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {u, v} := by
        ext t
        simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rcases h with rfl | rfl <;> assumption
      rw [h, ncard_pair huv, ite_eq_left ⟨hu, hv, huv⟩]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {u} := by
      ext t
      simp only [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨ht, rfl | rfl⟩
        · rfl
        · exact absurd ht hv
      · rintro rfl
        exact ⟨hu, Or.inl rfl⟩
    rw [h, ncard_singleton, ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu)]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = {v} := by
      ext t
      simp only [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨ht, rfl | rfl⟩
        · exact absurd ht hu
        · rfl
      · rintro rfl
        exact ⟨hv, Or.inr rfl⟩
    rw [h, ncard_singleton, ite_eq_right (fun h => hu h.1), ite_eq_left (Or.inr hv)]
  · have h : {t : ℝ | 0 < t ∧ (t = u ∨ t = v)} = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false, not_and, mem_ofPred_eq]
      rintro ht (rfl | rfl)
      · exact hu ht
      · exact hv ht
    rw [h, ncard_empty, ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv)]

-- For `a ≠ 0`, the positive roots of `a t² + b t + c` form a finite set.
theorem finite_setOf_pos_quadratic_eq_zero {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0}.Finite := by
  rcases lt_or_ge (discrim a b c) 0 with hΔ | hΔ
  · exact Set.finite_empty.subset fun t ht => (quadratic_ne_zero_of_discrim_neg hΔ ht.2).elim
  · refine (Set.toFinite ({(-b + √(discrim a b c)) / (2 * a),
      (-b - √(discrim a b c)) / (2 * a)} : Set ℝ)).subset fun t ht => ?_
    simpa only [mem_insert_iff, mem_singleton_iff] using
      (quadratic_eq_zero_iff_of_discrim_nonneg ha hΔ).mp ht.2

/-- **Number of positive roots of a real quadratic.** For reals `a > 0`, `b` and `c`, the number
of distinct positive roots of `a t² + b t + c` is `1` if `c < 0`; if `c = 0`, it is `1` when
`b < 0` and `0` when `b ≥ 0`; if `c > 0`, it is `2` when `b < 0` and the discriminant
`discrim a b c = b² - 4 a c` is positive, `1` when `b < 0` and the discriminant is zero, and `0`
otherwise. Chen et al. state these cases for one quadratic, the `g` of their model, whose leading
coefficient is `-q` with `0 < q < 1/2`, so that `-g` has the form above.

Source: L. Chen, C. Deng, M. H. Duong and T. A. Han, *On the number of equilibria of the
replicator-mutator dynamics for noisy social dilemmas*, Chaos Solitons Fractals 180 (2024),
114565 (preprint arXiv:2303.16558), Section 3.1, cases (a)–(c), for the quadratic `g` of the
preprint's Eq. (8) (the number of positive roots of a quadratic by the sign of its discriminant and
the signs of the sum and the product of its roots).
The source's cases leave out a zero root beside a positive one (here `c = 0` and `b < 0`), which
gives one positive root. -/
theorem ncard_setOf_pos_quadratic_eq_zero {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0}.ncard =
      if c < 0 then 1 else if c = 0 then (if b < 0 then 1 else 0)
      else if b < 0 ∧ 0 < discrim a b c then 2
      else if b < 0 ∧ discrim a b c = 0 then 1 else 0 := by
  rcases lt_or_ge (discrim a b c) 0 with hΔ | hΔ
  · have hc : 0 < c := by
      rw [discrim] at hΔ
      nlinarith [sq_nonneg b]
    have hP : {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0} = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false, not_and, mem_ofPred_eq]
      exact fun _ => quadratic_ne_zero_of_discrim_neg hΔ
    rw [hP, ncard_empty, ite_eq_right hc.not_gt, ite_eq_right hc.ne',
      ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2])]
  · set s := √(discrim a b c) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = b ^ 2 - 4 * a * c := by rw [hs_def, Real.sq_sqrt hΔ, discrim]
    have hP : {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0} =
        {t : ℝ | 0 < t ∧ (t = (-b + s) / (2 * a) ∨ t = (-b - s) / (2 * a))} := by
      ext t
      simp only [mem_ofPred_eq, quadratic_eq_zero_iff_of_discrim_nonneg ha.ne' hΔ, hs_def]
    rw [hP, ncard_pos_pair]
    have h2a : 0 < 2 * a := by linarith
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have h1 : b < s := by nlinarith
      have h2 : -b < s := by nlinarith
      have hu : 0 < (-b + s) / (2 * a) := div_pos (by linarith) h2a
      have hv : ¬ 0 < (-b - s) / (2 * a) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le)
      rw [ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu), ite_eq_left hc]
    · subst hc
      have hsabs : s = |b| := by
        rw [hs_def, discrim, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
      rw [ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
      rcases lt_or_ge b 0 with hb | hb
      · rw [abs_of_neg hb] at hsabs
        have hu : 0 < (-b + s) / (2 * a) := div_pos (by linarith) h2a
        have hv : ¬ 0 < (-b - s) / (2 * a) := by rw [hsabs]; simp
        rw [ite_eq_right (fun h => hv h.2.1), ite_eq_left (Or.inl hu), ite_eq_left hb]
      · rw [abs_of_nonneg hb] at hsabs
        have hu : ¬ 0 < (-b + s) / (2 * a) := by rw [hsabs]; simp
        have hv : ¬ 0 < (-b - s) / (2 * a) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le)
        rw [ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv),
          ite_eq_right (not_lt.mpr hb)]
    · have hsb : s ^ 2 < b ^ 2 := by nlinarith
      rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne']
      rcases lt_or_ge b 0 with hb | hb
      · have hlt : s < -b := by nlinarith
        have hu : 0 < (-b + s) / (2 * a) := div_pos (by linarith) h2a
        have hv : 0 < (-b - s) / (2 * a) := div_pos (by linarith) h2a
        rcases hΔ.lt_or_eq with hΔ' | hΔ'
        · have hs : 0 < s := Real.sqrt_pos.mpr hΔ'
          have huv : (-b + s) / (2 * a) ≠ (-b - s) / (2 * a) := by
            intro h
            rw [div_left_inj₀ h2a.ne'] at h
            linarith
          rw [ite_eq_left ⟨hu, hv, huv⟩, ite_eq_left ⟨hb, hΔ'⟩]
        · have hs : s = 0 := by rw [hs_def, ← hΔ', Real.sqrt_zero]
          rw [ite_eq_right (fun h => h.2.2 (by rw [hs, add_zero, sub_zero])),
            ite_eq_left (Or.inl hu), ite_eq_right (fun h => by linarith [h.2]),
            ite_eq_left ⟨hb, hΔ'.symm⟩]
      · have hlt : s < b := by nlinarith
        have hu : ¬ 0 < (-b + s) / (2 * a) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le)
        have hv : ¬ 0 < (-b - s) / (2 * a) :=
          not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le)
        rw [ite_eq_right (fun h => hu h.1), ite_eq_right (fun h => h.elim hu hv),
          ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1])]

/-- **Two positive roots of a real quadratic.** For reals $a > 0$, $b < 0$ and $c > 0$ such that
the discriminant $b^2 - 4ac$ (`discrim a b c`) is positive, the positive roots of
$a t^2 + b t + c$ are exactly $\frac{-b - \sqrt{b^2 - 4ac}}{2a}$ and
$\frac{-b + \sqrt{b^2 - 4ac}}{2a}$.

Source: derived here, from the quadratic formula. -/
theorem setOf_pos_quadratic_eq_zero_eq_pair {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c)
    (hΔ : 0 < discrim a b c) :
    {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0} =
      {(-b - √(discrim a b c)) / (2 * a), (-b + √(discrim a b c)) / (2 * a)} := by
  have hlt : √(discrim a b c) < -b := by
    rw [Real.sqrt_lt' (by linarith), discrim]
    nlinarith [mul_pos ha hc]
  have hs : 0 < √(discrim a b c) := Real.sqrt_pos.mpr hΔ
  have h2a : 0 < 2 * a := by linarith
  ext t
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    quadratic_eq_zero_iff_of_discrim_nonneg ha.ne' hΔ.le]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl)
    · exact ⟨div_pos (by linarith) h2a, Or.inr rfl⟩
    · exact ⟨div_pos (by linarith) h2a, Or.inl rfl⟩

/-- **A double positive root of a real quadratic.** For reals $a > 0$, $b < 0$ and $c$ such that
the discriminant $b^2 - 4ac$ (`discrim a b c`) is zero, the only positive root of
$a t^2 + b t + c$ is $-b/(2a)$.

Source: derived here, from the quadratic formula. -/
theorem setOf_pos_quadratic_eq_zero_eq_singleton {a b c : ℝ} (ha : 0 < a) (hb : b < 0)
    (hΔ : discrim a b c = 0) :
    {t : ℝ | 0 < t ∧ a * t ^ 2 + b * t + c = 0} = {-b / (2 * a)} := by
  have h2a : 0 < 2 * a := by linarith
  ext t
  simp only [mem_ofPred_eq, mem_singleton_iff,
    quadratic_eq_zero_iff_of_discrim_nonneg ha.ne' hΔ.ge, hΔ, Real.sqrt_zero, add_zero,
    sub_zero, or_self]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨div_pos (by linarith) h2a, rfl⟩

end Real
