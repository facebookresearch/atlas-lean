/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Rational approximations for the three-step continued fraction

For a natural number $\beta$ and positive integer coefficients $\omega_n$, the three-step
alternating series has a reduced rational approximant of denominator $q_{3n}$ for every $n \ge 1$.
The error is nonzero and at most $2^\beta/(\omega_n q_{3n}^{2+\beta})$.

## References

* Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with Predictable
  Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.4,
  pp. 1–11, Proposition 8, equations (3) and (11), and the denominator comparison in Theorem 9.
  The paper assumes $\beta \ge 1$; the approximation bound also holds for $\beta = 0$.
* The continued fraction expansion is `MetaMathlibExt.threeStepPattern_alternatingSeries_contFract`
  in `MathlibExt.NumberTheory.AlternatingSeriesContinuedFraction`.
-/

namespace MetaMathlibExt

open GenContFract

/-- **Reduced rational approximations of the three-step pattern.** Let $\beta$ be a natural
number, let $(\omega_n)_{n \ge 0}$ be positive integers, and let $q_n$ be the corresponding
three-step denominators. For every $n \ge 1$, there is a rational with reduced denominator
$q_{3n} \ge 3n$ that approximates $x = \sum_i (-1)^i/(q_i q_{i+1})$ with nonzero error at most
$2^\beta/(\omega_n q_{3n}^{2+\beta})$. The proof uses the $3n$th convergent as the witness. -/
public theorem threeStepPattern_exists_rat_approximation (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) (n : ℕ) (hn : 1 ≤ n) :
    let q := threeStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    ∃ r : ℚ, r.den = q (3 * n) ∧ 3 * n ≤ r.den ∧
      0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω n : ℝ) * (r.den : ℝ) ^ (2 + β)) := by
  intro q x
  obtain ⟨-, hhead, hfirst, hblocks⟩ := threeStepPattern_alternatingSeries_contFract β ω hω
  let a : ℕ → ℕ
    | 0 => ω 0
    | j + 1 => if j % 3 = 2 then ω (j / 3 + 1) * q j ^ β else 1
  have hrec (j : ℕ) : q (j + 2) = a (j + 1) * q (j + 1) + q j := by
    dsimp only [q, a]
    rw [threeStepPatternDen]
    split <;> simp_all only [one_mul, mul_right_comm]
  have hdigit (j : ℕ) : (GenContFract.of x).partDens.get? j = some (a j : ℝ) := by
    cases j with
    | zero => exact hfirst
    | succ j =>
      have hj : j = 3 * (j / 3) + j % 3 := by omega
      rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h
      · have hs : j + 1 = 3 * (j / 3) + 1 := by omega
        simpa [a, h, hs] using (hblocks (j / 3)).1
      · have hs : j + 1 = 3 * (j / 3) + 2 := by omega
        simpa [a, h, hs] using (hblocks (j / 3)).2.1
      · have hs : j + 1 = 3 * (j / 3) + 3 := by omega
        have hs' : j = 3 * (j / 3) + 2 := by omega
        simpa [a, h, hs, Nat.cast_mul, Nat.cast_pow, ← hs'] using (hblocks (j / 3)).2.2
  have hpair (j : ℕ) : (GenContFract.of x).s.get? j = some ⟨1, (a j : ℝ)⟩ := by
    obtain ⟨gp, hg, hb⟩ := exists_s_b_of_partDen (hdigit j)
    have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hg)
    simpa [← hb, ← ha] using hg
  have hinf (j : ℕ) : ¬ (GenContFract.of x).TerminatedAt j := by
    rw [terminatedAt_iff_partDen_none, hdigit]
    simp
  have hirr : Irrational x := by
    rintro ⟨r, hr⟩
    obtain ⟨j, hj⟩ := (terminates_iff_rat x).2 ⟨r, hr.symm⟩
    exact hinf j hj
  change (GenContFract.of x).h = 0 at hhead
  have hcon (j : ℕ) :
      (GenContFract.of x).dens j = (q j : ℝ) ∧ ∃ m : ℤ, (GenContFract.of x).nums j = m := by
    induction j using Nat.twoStepInduction with
    | zero =>
      exact ⟨by simp [q, threeStepPatternDen], 0, by rw [zeroth_num_eq_h, hhead, Int.cast_zero]⟩
    | one =>
      refine ⟨first_den_eq (hpair 0), 1, ?_⟩
      rw [first_num_eq (hpair 0), hhead, mul_zero, zero_add, Int.cast_one]
    | more j ih₀ ih₁ =>
      obtain ⟨hd₀, m₀, hm₀⟩ := ih₀
      obtain ⟨hd₁, m₁, hm₁⟩ := ih₁
      refine ⟨?_, (a (j + 1) : ℤ) * m₁ + m₀, ?_⟩
      · rw [dens_recurrence (hpair (j + 1)) hd₀ hd₁, hrec]
        simp
      · rw [nums_recurrence (hpair (j + 1)) hm₀ hm₁]
        simp
  have hgrow (j : ℕ) : j ≤ q j := by
    have h := succ_nth_fib_le_of_nth_den (v := x) (n := j) (.inr (hinf (j - 1)))
    rw [(hcon j).1] at h
    have hf := Nat.le_fib_add_one (j + 1)
    exact (by omega : j ≤ (j + 1).fib).trans (by exact_mod_cast h)
  have hmono : Monotone q := monotone_nat_of_le_succ fun j => by
    have h := of_den_mono (v := x) (n := j)
    rw [(hcon j).1, (hcon (j + 1)).1] at h
    exact_mod_cast h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  let i := 3 * (k + 1)
  have hi : i = (3 * k + 1) + 2 := by dsimp [i]; omega
  have hi' : i + 1 = (3 * k + 2) + 2 := by dsimp [i]; omega
  have hprev : q i ≤ 2 * q (3 * k + 2) := by
    rw [hi, hrec]
    have ha : a (3 * k + 1 + 1) = 1 := by simp [a, Nat.add_mod]
    rw [ha, one_mul, two_mul]
    exact Nat.add_le_add_left (hmono (by omega)) _
  have hnext : ω (k + 1) * q i * q (3 * k + 2) ^ β ≤ q (i + 1) := by
    have ha : a (3 * k + 2 + 1) = ω (k + 1) * q (3 * k + 2) ^ β := by
      have hd : (3 * k + 2) / 3 = k := by omega
      simp [a, Nat.add_mod, hd]
    rw [hi', hrec (3 * k + 2), ha, ← hi, mul_right_comm]
    exact Nat.le_add_right _ _
  obtain ⟨hd, m, hm⟩ := hcon i
  obtain ⟨hd', m', hm'⟩ := hcon (i + 1)
  -- The unit determinant ensures that the convergent is already in lowest terms.
  have hdet := SimpContFract.determinant (s := SimpContFract.of x) (hinf i)
  change (GenContFract.of x).nums i * (GenContFract.of x).dens (i + 1) -
    (GenContFract.of x).dens i * (GenContFract.of x).nums (i + 1) = (-1 : ℝ) ^ (i + 1) at hdet
  rw [hd, hd', hm, hm'] at hdet
  have hdetInt : m * (q (i + 1) : ℤ) - (q i : ℤ) * m' = (-1 : ℤ) ^ (i + 1) := by
    exact_mod_cast hdet
  let e : ℤ := (-1) ^ (i + 1)
  have hcop : IsCoprime m (q i : ℤ) := by
    refine ⟨e * q (i + 1), -(e * m'), ?_⟩
    calc
      _ = e * (m * q (i + 1) - q i * m') := by ring
      _ = e * e := by rw [hdetInt]
      _ = 1 := by simp [e, ← mul_pow]
  have hpos : 0 < q i := (by dsimp [i]; omega : 0 < i).trans_le (hgrow i)
  let r : ℚ := Rat.mk' m (q i) hpos.ne' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have hconv : (GenContFract.of x).convs i = (r : ℝ) := by
    rw [conv_eq_num_div_den, hd, hm, Rat.cast_def]
  refine ⟨r, rfl, hgrow i, abs_sub_pos.mpr (hirr.ne_rat r), ?_⟩
  have herror := abs_sub_convs_le (hinf i)
  rw [hconv, hd, hd'] at herror
  apply herror.trans
  have hposR : (0 : ℝ) < q i := by exact_mod_cast hpos
  have hposNext : (0 : ℝ) < q (i + 1) := by exact_mod_cast (Nat.zero_lt_succ i).trans_le (hgrow _)
  have hw : (0 : ℝ) < ω (k + 1) := by exact_mod_cast hω (k + 1)
  change 1 / ((q i : ℝ) * q (i + 1)) ≤
    2 ^ β / ((ω (k + 1) : ℝ) * (q i : ℝ) ^ (2 + β))
  rw [div_le_div_iff₀ (mul_pos hposR hposNext) (by positivity), one_mul, pow_add]
  have hp : (q i : ℝ) ^ β ≤ (2 * (q (3 * k + 2) : ℝ)) ^ β := by
    gcongr
    exact_mod_cast hprev
  rw [mul_pow] at hp
  have hnextR : (ω (k + 1) : ℝ) * q i * (q (3 * k + 2) : ℝ) ^ β ≤ q (i + 1) := by
    exact_mod_cast hnext
  calc
    _ ≤ (ω (k + 1) : ℝ) * ((q i : ℝ) ^ 2 * (2 ^ β * (q (3 * k + 2) : ℝ) ^ β)) := by
      gcongr
    _ = 2 ^ β * ((q i : ℝ) * ((ω (k + 1) : ℝ) * q i * (q (3 * k + 2) : ℝ) ^ β)) := by ring
    _ ≤ _ := by gcongr

end MetaMathlibExt
