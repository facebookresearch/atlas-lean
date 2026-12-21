/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HurwitzContinuedFractionFourSquares

/-!
# Sums of four squares via Hurwitz continued fractions

`MetaMathlibExt.hurwitz_four_squares` finds the unique crossing of the square root
by the denominator norms and proves the four-square identity there.
-/

open Complex
open scoped ComplexConjugate

namespace MetaMathlibExt

@[expose] public section

section Helpers

private def Gaussian (a : ℂ) : Prop := ∃ i j : ℤ, a.re = i ∧ a.im = j

private lemma Gaussian.add {a b : ℂ} (ha : Gaussian a) (hb : Gaussian b) : Gaussian (a + b) := by
  obtain ⟨i, j, hi, hj⟩ := ha
  obtain ⟨k, l, hk, hl⟩ := hb
  exact ⟨i + k, j + l, by simp [hi, hk], by simp [hj, hl]⟩

private lemma Gaussian.mul {a b : ℂ} (ha : Gaussian a) (hb : Gaussian b) : Gaussian (a * b) := by
  obtain ⟨i, j, hi, hj⟩ := ha
  obtain ⟨k, l, hk, hl⟩ := hb
  exact ⟨i * k - j * l, i * l + j * k, by simp [mul_re, hi, hj, hk, hl],
    by simp [mul_im, hi, hj, hk, hl]⟩

private lemma Gaussian.neg {a : ℂ} (ha : Gaussian a) : Gaussian (-a) := by
  obtain ⟨i, j, hi, hj⟩ := ha
  exact ⟨-i, -j, by simp [hi], by simp [hj]⟩

private lemma Gaussian.star {a : ℂ} (ha : Gaussian a) : Gaussian (conj a) := by
  obtain ⟨i, j, hi, hj⟩ := ha
  exact ⟨i, -j, by simp [hi], by simp [hj]⟩

private lemma gaussian_nat (n : ℕ) : Gaussian n := ⟨n, 0, by simp, by simp⟩

private lemma Gaussian.sq {a : ℂ} (ha : Gaussian a) : ∃ i : ℤ, ‖a‖ ^ 2 = i := by
  obtain ⟨i, j, hi, hj⟩ := ha
  refine ⟨i ^ 2 + j ^ 2, ?_⟩
  rw [← normSq_eq_norm_sq, normSq_apply, hi, hj]
  push_cast
  ring

private lemma gaussian_pq (z : ℂ) (n : ℕ) : Gaussian (hurwitzP z n) ∧ Gaussian (hurwitzQ z n) := by
  have hd (k : ℕ) : Gaussian (hurwitzDigit z k) := by
    refine ⟨⌊(hurwitzIter z k).re + 1 / 2⌋, ⌊(hurwitzIter z k).im + 1 / 2⌋, ?_, ?_⟩ <;>
      simp [hurwitzDigit, hurwitzRound, mul_re, mul_im]
  have h1 : Gaussian 1 := by simpa using gaussian_nat 1
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨hd 0, h1⟩
  | one =>
    obtain ⟨_, _, hp, hq, _⟩ := hurwitzPQ_recursion z 0
    rw [hp, hq]
    exact ⟨((hd 1).mul (hd 0)).add h1, hd 1⟩
  | more n ih ih' =>
    obtain ⟨_, _, _, _, hp, hq⟩ := hurwitzPQ_recursion z n
    rw [hp, hq]
    exact ⟨((hd _).mul ih'.1).add ih.1, ((hd _).mul ih'.2).add ih.2⟩

-- The Hermitian pairing of any two lattice vectors is divisible by w.
private lemma pairing {w : ℕ} {a : ℂ} (ha : Gaussian a)
    (hm : ∃ k : ℕ, conj a * a + 1 = (w : ℂ) * k)
    {p q u r : ℂ} (hp : Gaussian p) (hq : Gaussian q) (hu : Gaussian u) (hr : Gaussian r) :
    ∃ m : ℂ, Gaussian m ∧
      conj (a * q - w * p) * (a * r - w * u) + conj q * r = w * m := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨k * conj q * r + -(conj a * conj q * u) + -(conj p * a * r) + w * conj p * u,
    ((((gaussian_nat k).mul hq.star |>.mul hr).add ((ha.star.mul hq.star).mul hu).neg).add
      ((hp.star.mul ha).mul hr).neg).add (((gaussian_nat w).mul hp.star).mul hu), ?_⟩
  simp only [map_sub, map_mul, map_natCast]
  linear_combination conj q * r * hk

private lemma energy {w : ℕ} {a : ℂ} (ha : Gaussian a)
    (hm : ∃ k : ℕ, conj a * a + 1 = (w : ℂ) * k)
    {p q : ℂ} (hp : Gaussian p) (hq : Gaussian q) :
    ∃ k : ℤ, ‖a * q - w * p‖ ^ 2 + ‖q‖ ^ 2 = (w : ℝ) * k := by
  obtain ⟨m, ⟨i, j, hi, _⟩, he⟩ := pairing ha hm hp hq hp hq
  rw [mul_comm (conj _), mul_conj, mul_comm (conj q), mul_conj] at he
  exact ⟨i, by simpa only [add_re, ofReal_re, normSq_eq_norm_sq, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero, hi] using congrArg Complex.re he⟩

private lemma det (z : ℂ) (n : ℕ) :
    ‖hurwitzP z (n + 1) * hurwitzQ z n - hurwitzP z n * hurwitzQ z (n + 1)‖ = 1 := by
  induction n with
  | zero =>
    obtain ⟨hp, hq, hp', hq', _⟩ := hurwitzPQ_recursion z 0
    rw [hp, hq, hp', hq', mul_one, mul_comm (hurwitzDigit z 1), add_sub_cancel_left, norm_one]
  | succ n ih =>
    obtain ⟨_, _, _, _, hp, hq⟩ := hurwitzPQ_recursion z n
    rw [hp, hq, ← ih, ← norm_neg (hurwitzP z (n + 1) * _ - _)]
    congr 1
    ring

private lemma lakein {w : ℕ} {a z : ℂ} (hz : a = w * z) (n : ℕ)
    (hn : HurwitzLegal z n) (hq : 0 < ‖hurwitzQ z n‖) :
    ‖a * hurwitzQ z n - w * hurwitzP z n‖ * ‖hurwitzQ z n‖ ≤ w := by
  have h := (le_div_iff₀ (pow_pos hq 2)).mp (norm_sub_hurwitz_convergent_le z n hn)
  have he : a * hurwitzQ z n - w * hurwitzP z n =
      w * ((z - hurwitzP z n / hurwitzQ z n) * hurwitzQ z n) := by
    rw [hz, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hq)]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, mul_assoc, ← sq]
  exact mul_le_of_le_one_right (by positivity) h

private lemma error_step {w : ℕ} {a z : ℂ} (hz : a = w * z) (n : ℕ)
    (hn : HurwitzLegal z (n + 1)) :
    ∃ t : ℂ, |t.re| ≤ 1 / 2 ∧ |t.im| ≤ 1 / 2 ∧
      a * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1) =
        (a * hurwitzQ z n - w * hurwitzP z n) * t := by
  let v := hurwitzIter z (n + 1)
  obtain ⟨hr, hi⟩ := abs_re_sub_hurwitzRound_le v
  refine ⟨-(v - hurwitzRound v), by rwa [neg_re, abs_neg], by rwa [neg_im, abs_neg], ?_⟩
  have he (j : ℕ) (hj : HurwitzLegal z j) :
      a * hurwitzQ z j - w * hurwitzP z j =
        w * ((-1) ^ j * (∏ i ∈ Finset.range (j + 1), hurwitzIter z (i + 1))⁻¹) := by
    rw [← (hurwitzQ_mul_sub_hurwitzP z j hj).1, hz]
    ring
  rw [he _ hn, he n (fun j hj => hn j (by omega)), Finset.prod_range_succ _ (n + 1),
    mul_inv_rev, pow_succ, show hurwitzIter z (n + 2) = (v - hurwitzRound v)⁻¹ from rfl, inv_inv]
  ring

private lemma gram (e q f r : ℂ) :
    ‖conj e * f + conj q * r‖ ^ 2 + ‖e * r - q * f‖ ^ 2 =
      (‖e‖ ^ 2 + ‖q‖ ^ 2) * (‖f‖ ^ 2 + ‖r‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
    mul_im, conj_re, conj_im]
  ring

private lemma small_coord {i : ℤ} {x : ℝ} (h : |(i : ℝ) - 2 * x| < 1)
    (hx : |x| ≤ 1 / 2) : (i : ℝ) ^ 2 ≤ 1 := by
  have h' : |(i : ℝ)| < 2 := by
    rw [abs_lt] at h ⊢
    rw [abs_le] at hx
    constructor <;> linarith
  have hi : |i| < 2 := by exact_mod_cast h'
  have hi' : |(i : ℝ)| ≤ 1 := by exact_mod_cast (show |i| ≤ 1 by omega)
  nlinarith [sq_abs (i : ℝ), abs_nonneg (i : ℝ)]

-- At energy 2w, rounding forces both coordinates of the normalized pairing
-- into {-1, 0, 1}, whereas the Gram determinant forces its squared norm to be at least 3.
private lemma exclude_two {w : ℕ} {e q f r m t : ℂ} (hw : 0 < (w : ℝ))
    (he : ‖e‖ ^ 2 + ‖q‖ ^ 2 = 2 * (w : ℝ)) (hq : ‖q‖ ^ 2 < (w : ℝ))
    (hr : 2 * (w : ℝ) ≤ ‖f‖ ^ 2 + ‖r‖ ^ 2)
    (hd : ‖e * r - q * f‖ = w) (hm : Gaussian m)
    (hp : conj e * f + conj q * r = w * m)
    (ht : |t.re| ≤ 1 / 2) (ht' : |t.im| ≤ 1 / 2) (hf : f = e * t) : False := by
  have hsum : conj e * e + conj q * q = 2 * (w : ℂ) := by
    rw [mul_comm (conj e), mul_conj, mul_comm (conj q), mul_conj, ← ofReal_add,
      normSq_eq_norm_sq, normSq_eq_norm_sq, he]
    push_cast
    rfl
  have hid : w * e * (m - 2 * t) = conj q * (e * r - q * f) := by
    rw [hf] at hp ⊢
    linear_combination -e * hp + e * t * hsum
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hid
  simp only [norm_mul, Complex.norm_natCast, norm_conj, hd] at hnorm
  have hlt : ‖m - 2 * t‖ < 1 := by
    have hqe : ‖q‖ < ‖e‖ := by nlinarith [norm_nonneg q, norm_nonneg e]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (w : ℝ) * ‖e‖ by positivity)
    rw [hnorm, mul_one, mul_comm ‖q‖]
    exact mul_lt_mul_of_pos_left hqe hw
  obtain ⟨i, j, hi, hj⟩ := hm
  have h₁ := (abs_re_le_norm (m - 2 * t)).trans_lt hlt
  have h₂ := (abs_im_le_norm (m - 2 * t)).trans_lt hlt
  have hi' : |(i : ℝ) - 2 * t.re| < 1 := by simpa [mul_re, hi] using h₁
  have hj' : |(j : ℝ) - 2 * t.im| < 1 := by simpa [mul_im, hj] using h₂
  have hm' : ‖m‖ ^ 2 ≤ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hi, hj]
    nlinarith [small_coord hi' ht, small_coord hj' ht']
  have hg := gram e q f r
  rw [hp, norm_mul, Complex.norm_natCast, mul_pow, hd, he] at hg
  nlinarith only [hg, mul_le_mul_of_nonneg_left hm' (sq_nonneg (w : ℝ)),
    mul_le_mul_of_nonneg_left hr hw.le, sq_pos_of_pos hw]

private lemma crossing_energy {w : ℕ} {e q f r : ℂ} (hw : 0 < (w : ℝ))
    (hq : 0 < ‖q‖) (hsmall : ‖q‖ < Real.sqrt w) (hlarge : Real.sqrt w < ‖r‖)
    (hd : ‖e * r - q * f‖ = w) (hl : ‖e‖ * ‖q‖ ≤ w) (hl' : ‖f‖ * ‖r‖ ≤ w)
    (hk : ∃ k : ℤ, ‖e‖ ^ 2 + ‖q‖ ^ 2 = (w : ℝ) * k)
    (hj : ∃ j : ℤ, ‖f‖ ^ 2 + ‖r‖ ^ 2 = (w : ℝ) * j)
    (hm : ∃ m : ℂ, Gaussian m ∧ conj e * f + conj q * r = w * m)
    (ht : ∃ t : ℂ, |t.re| ≤ 1 / 2 ∧ |t.im| ≤ 1 / 2 ∧ f = e * t) :
    (w : ℝ) = ‖e‖ ^ 2 + ‖q‖ ^ 2 := by
  have hs := Real.sq_sqrt hw.le
  have hs0 := Real.sqrt_pos.mpr hw
  have hq' : ‖q‖ ^ 2 < (w : ℝ) := by nlinarith
  have hr' : (w : ℝ) < ‖r‖ ^ 2 := by nlinarith
  have hf : ‖f‖ < Real.sqrt w := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left hlarge hs0]
  have hb := norm_add_le (e * r - q * f) (q * f)
  rw [sub_add_cancel, hd, norm_mul, norm_mul] at hb
  have he : ‖e‖ - ‖q‖ < Real.sqrt w := by
    by_contra! h
    nlinarith only [hb, hs, mul_lt_mul_of_pos_left hf hq,
      mul_lt_mul_of_pos_left hlarge hs0, mul_le_mul_of_nonneg_right h (norm_nonneg r),
      mul_lt_mul_of_pos_left hlarge hq]
  have hlow : -Real.sqrt w < ‖e‖ - ‖q‖ := by linarith [norm_nonneg e]
  have hbound : ‖e‖ ^ 2 + ‖q‖ ^ 2 < 3 * (w : ℝ) := by
    nlinarith only [hs, hl, mul_pos (sub_pos.mpr he) (sub_pos.mpr hlow)]
  obtain ⟨k, hk⟩ := hk
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_right (by rw [← hk]; positivity :
    0 < (w : ℝ) * k) hw.le
  have hk3 : (k : ℝ) < 3 := by nlinarith
  have hki : 0 < k := by exact_mod_cast hk0
  have hki' : k < 3 := by exact_mod_cast hk3
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · simpa using hk.symm
  obtain ⟨j, hj⟩ := hj
  have hj1 : (1 : ℝ) < j := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [mul_one, ← hj]
    nlinarith
  have hj2 : 2 ≤ j := by
    have : 1 < j := by exact_mod_cast hj1
    omega
  have hr : 2 * (w : ℝ) ≤ ‖f‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hj, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj2) hw.le
  obtain ⟨m, hm, hp⟩ := hm
  obtain ⟨t, ht, ht', hf'⟩ := ht
  exact (exclude_two hw (by simpa [mul_comm] using hk) hq' hr hd hm hp ht ht' hf').elim

private lemma denom_mono {z : ℂ} {i j : ℕ} (hj : HurwitzLegal z j) (hij : i ≤ j) :
    ‖hurwitzQ z i‖ ≤ ‖hurwitzQ z j‖ := by
  induction hij with
  | refl => exact le_rfl
  | step h ih =>
    exact (ih (fun k hk => hj k (by omega))).trans (norm_hurwitzQ_lt_succ z _ hj).le

private lemma extend {w : ℕ} {a z : ℂ} (hw : 1 < (w : ℝ)) (ha : Gaussian a)
    (hm : ∃ k : ℕ, conj a * a + 1 = (w : ℂ) * k) (hz : a = w * z)
    (n : ℕ) (hn : HurwitzLegal z n) (hq : ‖hurwitzQ z n‖ ≤ Real.sqrt w) :
    HurwitzLegal z (n + 1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · exact hn j h
  intro he
  have hi : hurwitzIter z (j + 1) = 0 := by
    change (hurwitzIter z j - hurwitzDigit z j)⁻¹ = 0
    rw [he, sub_self, inv_zero]
  have herr := (hurwitzQ_mul_sub_hurwitzP z j hn).1
  rw [Finset.prod_range_succ, hi, mul_zero, inv_zero, mul_zero] at herr
  have heq : a * hurwitzQ z j - w * hurwitzP z j = 0 := by
    rw [hz]
    linear_combination (w : ℂ) * herr
  obtain ⟨hp, hg⟩ := gaussian_pq z j
  obtain ⟨m, gm, hm'⟩ := pairing ha hm (p := 0) (q := 1) (by simpa using gaussian_nat 0)
    (by simpa using gaussian_nat 1) hp hg
  rw [heq, mul_zero, zero_add, map_one, one_mul] at hm'
  have hpos := denom_mono hn (Nat.zero_le j)
  rw [(hurwitzPQ_recursion z 0).2.1, norm_one] at hpos
  rw [hm', norm_mul, Complex.norm_natCast] at hq hpos
  obtain ⟨k, hk⟩ := gm.sq
  have hnz : 0 < ‖m‖ := pos_of_mul_pos_right (by linarith : 0 < (w : ℝ) * ‖m‖) (by positivity)
  have hk0 : 0 < k := by exact_mod_cast (hk ▸ sq_pos_of_pos hnz : (0 : ℝ) < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hm1 : 1 ≤ ‖m‖ := by nlinarith
  have hs : Real.sqrt w < (w : ℝ) := by nlinarith [Real.sq_sqrt (show 0 ≤ (w : ℝ) by positivity)]
  nlinarith

private lemma crossing {w : ℕ} {a z : ℂ} (hw : 1 < (w : ℝ)) (ha : Gaussian a)
    (hm : ∃ k : ℕ, conj a * a + 1 = (w : ℂ) * k) (hz : a = w * z) :
    ∃ n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
      Real.sqrt w < ‖hurwitzQ z (n + 1)‖ := by
  by_contra h
  have aux (n : ℕ) : HurwitzLegal z n ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
      (n : ℝ) + 1 ≤ ‖hurwitzQ z n‖ ^ 2 := by
    induction n with
    | zero =>
      rw [(hurwitzPQ_recursion z 0).2.1, norm_one]
      exact ⟨fun j hj => by omega, Real.one_le_sqrt.mpr hw.le, by norm_num⟩
    | succ n ih =>
      obtain ⟨hn, hq, hb⟩ := ih
      have hn' := extend hw ha hm hz n hn hq
      refine ⟨hn', le_of_not_gt (fun ht => h ⟨n, hn', hq, ht⟩), ?_⟩
      have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_hurwitzQ_lt_succ z n hn')
      obtain ⟨i, hi⟩ := (gaussian_pq z n).2.sq
      obtain ⟨j, hj⟩ := (gaussian_pq z (n + 1)).2.sq
      rw [hi, hj] at hlt
      have hij : i < j := by exact_mod_cast hlt
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
      rw [Nat.cast_succ]
      linarith
  obtain ⟨_, hq, hb⟩ := aux w
  nlinarith [Real.sq_sqrt (show 0 ≤ (w : ℝ) by positivity), norm_nonneg (hurwitzQ z w)]

end Helpers

/-- **Sums of four squares via Hurwitz continued fractions.** Let $w$, $x$, $y$ be natural numbers
such that $w$ is odd and not a perfect square, $2x < w$, $2y < w$ and $w$ divides
$x^2 + y^2 + 1$. Expand $z = (x + yi)/w$ by the Hurwitz algorithm, with convergent numerators
$P_n$ and convergent denominators $Q_n$. Then there is exactly one natural number $n$ such that
$n + 1$ is a legal index for $z$, $|Q_n| \le \sqrt{w} < |Q_{n+1}|$, and, if $|Q_n| \ne \sqrt{w}$,
$w = |(x + yi) Q_n - w P_n|^2 + |Q_n|^2$.

When it holds, the last identity is a representation of $w$ as a sum of four squares.

Source: Zhaonan Wang and Yingpu Deng, *Finding Sums of Four Squares via Complex Continued
Fractions*, INTEGERS 24 (2024), Article A25, Theorem 1 (`integers-2024-A25-thm-1`). -/
public theorem hurwitz_four_squares (w x y : ℕ) (hw : Odd w) (hsq : ¬ IsSquare w)
    (hx : 2 * x < w) (hy : 2 * y < w) (hmod : w ∣ x ^ 2 + y ^ 2 + 1) :
    let z : ℂ := (x + y * I) / w
    ∃! n, HurwitzLegal z (n + 1) ∧ ‖hurwitzQ z n‖ ≤ Real.sqrt w ∧
        Real.sqrt w < ‖hurwitzQ z (n + 1)‖ ∧
        (‖hurwitzQ z n‖ ≠ Real.sqrt w →
          (w : ℝ) = normSq ((x + y * I) * hurwitzQ z n - w * hurwitzP z n) +
            normSq (hurwitzQ z n))
    := by
  let a : ℂ := x + y * I
  let z : ℂ := a / w
  have hw1 : 1 < w := by
    obtain ⟨k, hk⟩ := hw
    have hxy : max x y ≤ k := max_le (by omega) (by omega)
    by_cases h : max x y = 0
    · have h1 : w ≠ 1 := fun he => hsq ⟨1, by simpa using he⟩
      omega
    · omega
  have hw' : 1 < (w : ℝ) := by exact_mod_cast hw1
  have hw0 : 0 < (w : ℝ) := by linarith
  have hz : a = w * z := by
    exact (mul_div_cancel₀ a (show (w : ℂ) ≠ 0 by exact_mod_cast (show w ≠ 0 by omega))).symm
  have ha : Gaussian a := ⟨x, y, by simp [a, mul_re], by simp [a, mul_im]⟩
  have hm : ∃ k : ℕ, conj a * a + 1 = (w : ℂ) * k := by
    obtain ⟨k, hk⟩ := hmod
    refine ⟨k, ?_⟩
    rw [mul_comm, mul_conj]
    have he : normSq a + 1 = (w : ℝ) * k := by
      simpa [a, normSq_apply, mul_re, mul_im, pow_two] using
        (show (x : ℝ) ^ 2 + (y : ℝ) ^ 2 + 1 = (w : ℝ) * k by exact_mod_cast hk)
    exact_mod_cast congrArg Complex.ofReal he
  obtain ⟨n, hn, hq, hr⟩ := crossing hw' ha hm hz
  refine ⟨n, ⟨hn, hq, hr, ?_⟩, ?_⟩
  · intro hne
    have hn' : HurwitzLegal z n := fun j hj => hn j (by omega)
    have hpos := denom_mono hn' (Nat.zero_le n)
    rw [(hurwitzPQ_recursion z 0).2.1, norm_one] at hpos
    have hq0 : 0 < ‖hurwitzQ z n‖ := by linarith
    have hr0 := lt_trans (Real.sqrt_pos.mpr hw0) hr
    obtain ⟨hp, hg⟩ := gaussian_pq z n
    obtain ⟨hu, hg'⟩ := gaussian_pq z (n + 1)
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    refine crossing_energy hw0 hq0 (lt_of_le_of_ne hq hne) hr ?_ (lakein hz n hn' hq0)
      (lakein hz _ hn hr0) (energy ha hm hp hg) (energy ha hm hu hg')
      (pairing ha hm hp hg hu hg') (error_step hz n hn)
    have hd := det z n
    rw [show (a * hurwitzQ z n - w * hurwitzP z n) * hurwitzQ z (n + 1) -
        hurwitzQ z n * (a * hurwitzQ z (n + 1) - w * hurwitzP z (n + 1)) =
        w * (hurwitzP z (n + 1) * hurwitzQ z n - hurwitzP z n * hurwitzQ z (n + 1)) by ring,
      norm_mul, hd, mul_one, Complex.norm_natCast]
  · rintro m ⟨hm', hsmall, hlarge, _⟩
    rcases lt_trichotomy m n with h | h | h
    · exact (not_lt_of_ge ((denom_mono (j := n) (fun j hj => hn j (by omega)) h).trans hq)
        hlarge).elim
    · exact h
    · exact (not_lt_of_ge ((denom_mono (j := m) (fun j hj => hm' j (by omega)) h).trans hsmall)
        hr).elim

end

end MetaMathlibExt
