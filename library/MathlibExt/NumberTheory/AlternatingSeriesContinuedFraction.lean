/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Analysis.PSeries
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Continued fractions of alternating series

The alternating series formed from successive two-step or three-step pattern denominators has
the prescribed continued fraction. The two-step and three-step denominator sequences are
defined by their continuant recurrences.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Convergent denominators of the two-step pattern.** For a natural number $\beta$ and a
sequence $(\omega_n)_{n \ge 0}$ of natural numbers, define natural numbers $q_n$ by $q_0 = 1$,
$q_1 = \omega_0$, and for every $n \ge 0$, $q_{2n+2} = q_{2n+1} + q_{2n}$ and
$q_{2n+3} = \omega_{n+1} q_{2n+1}^\beta q_{2n+2} + q_{2n+1}$.

When the $\omega_n$ are positive, these are the convergent denominators of the continued fraction
$[0; \omega_0, 1, \omega_1 q_1^\beta, 1, \omega_2 q_3^\beta, 1, \dots]$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Section 2.1, displays (e2) and (e22). -/
public def twoStepPatternDen (β : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => ω 0
  | n + 2 => if n % 2 = 0 then twoStepPatternDen β ω (n + 1) + twoStepPatternDen β ω n
      else ω (n / 2 + 1) * twoStepPatternDen β ω n ^ β * twoStepPatternDen β ω (n + 1) +
        twoStepPatternDen β ω n

/-- **Small values of the two-step pattern denominators.** For $\beta = 1$ and $\omega_n = 1$ for
all $n$, the convergent denominators $q_0, \dots, q_7$ of the two-step pattern are
$1, 1, 2, 3, 5, 18, 23, 432$ (the paper's first example).

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Section 2.1, first example. -/
public theorem twoStepPatternDen_one_one :
    (List.range 8).map (twoStepPatternDen 1 fun _ => 1) = [1, 1, 2, 3, 5, 18, 23, 432] := by
  decide

/-- **Convergent denominators of the three-step pattern.** For a natural number $\beta$ and a
sequence $(\omega_n)_{n \ge 0}$ of natural numbers, define natural numbers $q_n$ by $q_0 = 1$,
$q_1 = \omega_0$, and for every $n \ge 0$, $q_{3n+2} = q_{3n+1} + q_{3n}$,
$q_{3n+3} = q_{3n+2} + q_{3n+1}$ and $q_{3n+4} = \omega_{n+1} q_{3n+3} q_{3n+2}^\beta + q_{3n+2}$.

When the $\omega_n$ are positive, these are the convergent denominators of the continued fraction
$[0; \omega_0, 1, 1, \omega_1 q_2^\beta, 1, 1, \omega_2 q_5^\beta, \dots]$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Section 2.2, displays (e3) and (e33). -/
public def threeStepPatternDen (β : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => ω 0
  | n + 2 => if n % 3 = 2 then
        ω (n / 3 + 1) * threeStepPatternDen β ω (n + 1) * threeStepPatternDen β ω n ^ β +
          threeStepPatternDen β ω n
      else threeStepPatternDen β ω (n + 1) + threeStepPatternDen β ω n

/-- **Small values of the three-step pattern denominators.** For $\beta = 1$ and $\omega_n = 1$
for all $n$, the convergent denominators $q_0, \dots, q_7$ of the three-step pattern are
$1, 1, 2, 3, 8, 11, 19, 220$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Section 2.2, display (e33). -/
public theorem threeStepPatternDen_one_one :
    (List.range 8).map (threeStepPatternDen 1 fun _ => 1) = [1, 1, 2, 3, 8, 11, 19, 220] := by
  decide

namespace threeStepPattern_alternatingSeries_contFract

open GenContFract

/-- Read the digits from fractional parts satisfying the continued fraction algorithm. -/
private theorem digits_of_fracts (a : ℕ → ℕ) (f : ℕ → ℝ)
    (hpos : ∀ n, 0 < f n) (hlt : ∀ n, f n < 1)
    (hstep : ∀ n, (f n)⁻¹ = a n + f (n + 1)) :
    (GenContFract.of (f 0)).h = 0 ∧
      ∀ n, (GenContFract.of (f 0)).partDens.get? n = some (a n : ℝ) := by
  have hfloor : ⌊f 0⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨(hpos 0).le, hlt 0⟩
  refine ⟨by rw [of_h_eq_floor, hfloor, Int.cast_zero], ?_⟩
  have step (n : ℕ) : IntFractPair.of (f n)⁻¹ = ⟨a n, f (n + 1)⟩ := by
    have hf : ⌊(f n)⁻¹⌋ = (a n : ℤ) := by
      rw [hstep, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hpos (n + 1), hlt (n + 1)]
    simp only [IntFractPair.of, Int.fract, hf, Int.cast_natCast]
    rw [hstep, add_sub_cancel_left]
  have stream (n : ℕ) : IntFractPair.stream (f 0) (n + 1) = some ⟨a n, f (n + 1)⟩ := by
    induction n with
    | zero =>
      have hzero : IntFractPair.stream (f 0) 0 = some ⟨0, f 0⟩ := by
        simp [IntFractPair.stream, IntFractPair.of, Int.fract, hfloor]
      rw [IntFractPair.stream_succ_of_some hzero (hpos 0).ne', step]
    | succ n ih => rw [IntFractPair.stream_succ_of_some ih (hpos _).ne', step]
  intro n
  change ((GenContFract.of (f 0)).s.get? n).map Pair.b = _
  simp [get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)]

/-- Positive decreasing term magnitudes give strictly positive alternating tails. -/
private theorem alternating_tails (u : ℕ → ℝ) (hu : StrictAnti u) (hs : Summable u) :
    let t := fun n : ℕ => ∑' i : ℕ, (-1 : ℝ) ^ i * u (i + n)
    (∀ n, 0 < t n) ∧ ∀ n, t n + t (n + 1) = u n := by
  intro t
  have shifted (n : ℕ) : Summable (fun i => u (i + n)) := (summable_nat_add_iff n).2 hs
  constructor
  · intro n
    have lower := Antitone.alternating_series_le_tendsto
      (shifted n).tendsto_alternating_series_tsum
      (fun _ _ h => hu.antitone (Nat.add_le_add_right h n)) 1
    have hlt := hu (Nat.lt_succ_self n)
    apply lt_of_lt_of_le _ lower
    simpa [Finset.sum_range_succ, Nat.add_comm 1 n, sub_eq_add_neg] using sub_pos.mpr hlt
  · intro n
    have h := (shifted n).alternating.tsum_eq_zero_add
    apply eq_sub_iff_add_eq.mp
    simpa [t, pow_succ, Nat.add_right_comm, Nat.add_assoc, tsum_neg, sub_eq_add_neg] using h

/-- If $q_0 = 1$, $q_1 = a_0 > 0$ and $q_{n+2} = a_{n+1} q_{n+1} + q_n$ for all $n$, then
every $q_n$ is positive. -/
private theorem continuant_pos (q a : ℕ → ℕ) (h₀ : q 0 = 1) (ha₀ : 0 < a 0) (h₁ : q 1 = a 0)
    (hrec : ∀ n, q (n + 2) = a (n + 1) * q (n + 1) + q n) (n : ℕ) : 0 < q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h₀]
  | one => simpa [h₁] using ha₀
  | more n ih _ => rw [hrec]; omega

/-- The continuant recurrence gives linear denominator growth and decreasing term magnitudes. -/
private theorem reciprocal_products (q a : ℕ → ℕ) (h₀ : q 0 = 1) (ha : ∀ n, 0 < a n)
    (h₁ : q 1 = a 0) (hrec : ∀ n, q (n + 2) = a (n + 1) * q (n + 1) + q n) :
    let u := fun n => 1 / ((q n : ℝ) * q (n + 1))
    (∀ n, 0 < q n) ∧ StrictAnti u ∧ Summable u := by
  intro u
  have hq := continuant_pos q a h₀ (ha 0) h₁ hrec
  have inc (n : ℕ) : q (n + 1) < q (n + 2) := by
    rw [hrec]
    exact (Nat.le_mul_of_pos_left _ (ha _)).trans_lt (Nat.lt_add_of_pos_right (hq n))
  have mono : Monotone q := monotone_nat_of_le_succ fun n => by
    cases n with
    | zero => rw [h₀, h₁]; exact ha 0
    | succ n => exact (inc n).le
  have grow (n : ℕ) : n + 1 ≤ q (n + 1) := by
    induction n with
    | zero => exact hq 1
    | succ n ih => exact lt_of_le_of_lt ih (inc n)
  refine ⟨hq, strictAnti_nat_of_succ_lt (fun n => ?_), ?_⟩
  · dsimp [u]
    have pos (k : ℕ) : (0 : ℝ) < q k := by exact_mod_cast hq k
    apply one_div_lt_one_div_of_lt (mul_pos (pos _) (pos _))
    rw [mul_comm (q n : ℝ)]
    apply mul_lt_mul_of_pos_left _ (pos _)
    exact_mod_cast (mono (Nat.le_succ n)).trans_lt (inc n)
  · apply (summable_nat_add_iff 1).mp
    have square := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have bound := (summable_nat_add_iff 1).mpr square
    apply Summable.of_nonneg_of_le (f := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
      (fun n => by dsimp [u]; positivity) _ bound
    intro n
    dsimp [u]
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    gcongr
    · exact grow n
    · exact (grow n).trans (inc n).le

/-- Scale each tail by its initial denominator. The resulting positive remainders satisfy
the Euclidean algorithm, so successive remainder ratios are precisely the fractional parts. -/
private theorem digits_of_denominators (q a : ℕ → ℕ) (h₀ : q 0 = 1) (ha : ∀ n, 0 < a n)
    (h₁ : q 1 = a 0) (hrec : ∀ n, q (n + 2) = a (n + 1) * q (n + 1) + q n) :
    let s := fun n : ℕ => (-1 : ℝ) ^ n / ((q n : ℝ) * q (n + 1))
    Summable s ∧ (GenContFract.of (∑' n, s n)).h = 0 ∧
      ∀ n, (GenContFract.of (∑' n, s n)).partDens.get? n = some (a n : ℝ) := by
  intro s
  let u (n : ℕ) : ℝ := 1 / ((q n : ℝ) * q (n + 1))
  let t (n : ℕ) := ∑' i : ℕ, (-1 : ℝ) ^ i * u (i + n)
  obtain ⟨hq, hu, hsum⟩ := reciprocal_products q a h₀ ha h₁ hrec
  obtain ⟨ht, htail⟩ := alternating_tails u hu hsum
  have pos (n : ℕ) : (0 : ℝ) < q n := by exact_mod_cast hq n
  let r : ℕ → ℝ
    | 0 => 1
    | n + 1 => q n * t n
  have hr (n : ℕ) : 0 < r n := by
    cases n with
    | zero => exact zero_lt_one
    | succ n => exact mul_pos (pos n) (ht n)
  have det (n : ℕ) : q (n + 1) * r (n + 1) + q n * r (n + 2) = (1 : ℝ) := by
    change q (n + 1) * (q n * t n) + q n * (q (n + 1) * t (n + 1)) = (1 : ℝ)
    calc
      _ = (q n : ℝ) * q (n + 1) * (t n + t (n + 1)) := by ring
      _ = 1 := by
        rw [htail n]
        exact mul_one_div_cancel (mul_pos (pos _) (pos _)).ne'
  have rem (n : ℕ) : r n = a n * r (n + 1) + r (n + 2) := by
    cases n with
    | zero => simpa [h₀, h₁] using (det 0).symm
    | succ n =>
      have step : (q (n + 2) : ℝ) = a (n + 1) * (q (n + 1) : ℝ) + q n := by
        exact_mod_cast hrec n
      have next := det (n + 1)
      rw [show n + 1 + 1 = n + 2 by rfl, step] at next
      apply mul_left_cancel₀ (pos (n + 1)).ne'
      linear_combination det n - next
  let f (n : ℕ) := r (n + 1) / r n
  have hf (n : ℕ) : 0 < f n := div_pos (hr (n + 1)) (hr n)
  have hlt (n : ℕ) : f n < 1 := by
    apply (div_lt_one (hr n)).2
    calc
      r (n + 1) ≤ (a n : ℝ) * r (n + 1) := le_mul_of_one_le_left (hr (n + 1)).le
        (by exact_mod_cast (ha n : 1 ≤ a n))
      _ < r n := by linarith only [rem n, hr (n + 2)]
  have hstep (n : ℕ) : (f n)⁻¹ = a n + f (n + 1) := by
    change (r (n + 1) / r n)⁻¹ = a n + r (n + 2) / r (n + 1)
    rw [inv_div, rem n, add_div, mul_div_cancel_right₀ _ (hr (n + 1)).ne']
  have hstart : f 0 = ∑' n, s n := by
    simp [f, r, h₀, t, u, s, div_eq_mul_inv]
  have digits := digits_of_fracts a f hf hlt hstep
  rw [hstart] at digits
  refine ⟨?_, digits⟩
  simpa [s, div_eq_mul_inv] using hsum.alternating

/-- Let $q_0 = 1$, $q_1 = a_0 > 0$, and $q_{n+2} = a_{n+1} q_{n+1} + q_n$ for all $n$. If every
$\omega_m$ is positive and, for every $n$, the digit $a_{n+1}$ is either $1$ or
$\omega_m q_n^\beta$ for some $m$, then every digit $a_n$ is positive. -/
private theorem pattern_digits_pos (β : ℕ) (ω : ℕ → ℕ) (hω : ∀ n, 0 < ω n) (q a : ℕ → ℕ)
    (h₀ : q 0 = 1) (ha₀ : 0 < a 0) (h₁ : q 1 = a 0)
    (hrec : ∀ n, q (n + 2) = a (n + 1) * q (n + 1) + q n)
    (ha : ∀ n, a (n + 1) = 1 ∨ ∃ m, ω m * q n ^ β = a (n + 1)) :
    ∀ n, 0 < a n := by
  have hq := continuant_pos q a h₀ ha₀ h₁ hrec
  rintro (_ | n)
  · exact ha₀
  rcases ha n with h | ⟨m, h⟩
  · rw [h]; exact Nat.one_pos
  · rw [← h]; exact Nat.mul_pos (hω m) (pow_pos (hq n) β)

end threeStepPattern_alternatingSeries_contFract

/-- **Three-step pattern as an alternating series.** Let $\beta$ be a natural number, let
$(\omega_n)_{n \ge 0}$ be positive integers, and let $(q_n)_{n \ge 0}$ be the convergent
denominators of the three-step pattern for $\beta$ and $(\omega_n)$. Then the series
$\sum_{i \ge 0} (-1)^i / (q_i q_{i+1})$ converges absolutely, and its sum $x$ has continued
fraction expansion $[a_0; a_1, a_2, \dots]$ with $a_0 = 0$, $a_1 = \omega_0$, and
$a_{3n+2} = a_{3n+3} = 1$ and $a_{3n+4} = \omega_{n+1} q_{3n+2}^\beta$ for every $n \ge 0$; that is,
$x = [0; \omega_0, 1, 1, \omega_1 q_2^\beta, 1, 1, \omega_2 q_5^\beta, \dots]$.

The paper assumes $\beta \ge 1$; the statement here also allows $\beta = 0$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Proposition 8, under the hypotheses (e3) of Section 2.2. -/
public theorem threeStepPattern_alternatingSeries_contFract (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) :
    let q := threeStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    Summable (fun i : ℕ => (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))) ∧
      (GenContFract.of x).h = 0 ∧ (GenContFract.of x).partDens.get? 0 = some (ω 0 : ℝ) ∧
      ∀ n : ℕ, (GenContFract.of x).partDens.get? (3 * n + 1) = some 1 ∧
        (GenContFract.of x).partDens.get? (3 * n + 2) = some 1 ∧
        (GenContFract.of x).partDens.get? (3 * n + 3) =
          some ((ω (n + 1) : ℝ) * q (3 * n + 2) ^ β) := by
  intro q x
  let a : ℕ → ℕ
    | 0 => ω 0
    | n + 1 => if n % 3 = 2 then ω (n / 3 + 1) * q n ^ β else 1
  have hrec (n : ℕ) : q (n + 2) = a (n + 1) * q (n + 1) + q n := by
    dsimp only [q, a]
    rw [threeStepPatternDen]
    split <;> simp_all only [one_mul, mul_right_comm]
  have apos := threeStepPattern_alternatingSeries_contFract.pattern_digits_pos β ω hω q a
    rfl (hω 0) rfl hrec fun n => by dsimp [a]; split <;> simp [exists_or]
  obtain ⟨hs, hhead, hdigit⟩ :=
    threeStepPattern_alternatingSeries_contFract.digits_of_denominators q a rfl apos rfl hrec
  refine ⟨hs, hhead, hdigit 0, fun n => ⟨?_, ?_, ?_⟩⟩
  · simpa [a] using hdigit (3 * n + 1)
  · simpa [a, Nat.add_mod] using hdigit (3 * n + 2)
  · have hdiv : (3 * n + 2) / 3 = n := by omega
    simpa [a, Nat.add_mod, hdiv] using hdigit (3 * n + 3)

/-- **Two-step pattern as an alternating series.** Let $\beta$ be a natural number, let
$(\omega_n)_{n \ge 0}$ be positive integers, and let $(q_n)_{n \ge 0}$ be the convergent
denominators of the two-step pattern for $\beta$ and $(\omega_n)$. Then the series
$\sum_{i \ge 0} (-1)^i / (q_i q_{i+1})$ converges absolutely, and its sum $x$ has continued
fraction expansion $[a_0; a_1, a_2, \dots]$ with $a_0 = 0$, $a_1 = \omega_0$, and
$a_{2n+2} = 1$ and $a_{2n+3} = \omega_{n+1} q_{2n+1}^\beta$ for every $n \ge 0$; that is,
$x = [0; \omega_0, 1, \omega_1 q_1^\beta, 1, \omega_2 q_3^\beta, 1, \dots]$.

The paper assumes $\beta \ge 1$; the statement here also allows $\beta = 0$.

Source: Khalil Ayadi, Chiheb Ben Bechir, and Maher Saadaoui, *Continued Fractions with
Predictable Patterns and Transcendental Numbers*, Journal of Integer Sequences 28 (2025),
Article 25.1.4, Proposition 2, under the hypotheses (e2) of Section 2.1. -/
public theorem twoStepPattern_alternatingSeries_contFract (β : ℕ) (ω : ℕ → ℕ)
    (hω : ∀ n, 0 < ω n) :
    let q := twoStepPatternDen β ω
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    Summable (fun i : ℕ => (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))) ∧
      (GenContFract.of x).h = 0 ∧ (GenContFract.of x).partDens.get? 0 = some (ω 0 : ℝ) ∧
      ∀ n : ℕ, (GenContFract.of x).partDens.get? (2 * n + 1) = some 1 ∧
        (GenContFract.of x).partDens.get? (2 * n + 2) =
          some ((ω (n + 1) : ℝ) * q (2 * n + 1) ^ β) := by
  intro q x
  let a : ℕ → ℕ
    | 0 => ω 0
    | n + 1 => if n % 2 = 0 then 1 else ω (n / 2 + 1) * q n ^ β
  have hrec (n : ℕ) : q (n + 2) = a (n + 1) * q (n + 1) + q n := by
    dsimp only [q, a]
    rw [twoStepPatternDen]
    split <;> simp_all only [one_mul]
  have apos := threeStepPattern_alternatingSeries_contFract.pattern_digits_pos β ω hω q a
    rfl (hω 0) rfl hrec fun n => by dsimp [a]; split <;> simp [exists_or]
  obtain ⟨hs, hhead, hdigit⟩ :=
    threeStepPattern_alternatingSeries_contFract.digits_of_denominators q a rfl apos rfl hrec
  refine ⟨hs, hhead, hdigit 0, fun n => ⟨?_, ?_⟩⟩
  · simpa [a] using hdigit (2 * n + 1)
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    simpa [a, Nat.add_mod, hdiv] using hdigit (2 * n + 2)

section Convergents

open GenContFract

/-- **Reduced convergents with denominators given by a recurrence.** Let $x$ be a real number whose
continued fraction expansion (`GenContFract.of x`) has integer part $0$ and partial denominators
$a_0, a_1, a_2, \ldots$, which are natural numbers, and let $(q_j)_{j \ge 0}$ be natural numbers
with $q_0 = 1$, $q_1 = a_0$ and $q_{j+2} = a_{j+1} q_{j+1} + q_j$ for all $j \ge 0$. Then for every
$i \ge 1$ there is a rational number $r$ whose denominator in lowest terms is $q_i$, with
$q_i \ge i$ and $0 < |x - r| \le 1/(q_i q_{i+1})$; namely $r$ is the $i$-th convergent of $x$.

Source: derived here from Mathlib's `GenContFract.abs_sub_convs_le` and
`SimpContFract.determinant`. -/
public theorem exists_rat_den_eq_abs_sub_le_of_partDens {x : ℝ} {a q : ℕ → ℕ}
    (hhead : (GenContFract.of x).h = 0)
    (hdigit : ∀ j, (GenContFract.of x).partDens.get? j = some (a j : ℝ))
    (hq0 : q 0 = 1) (hq1 : q 1 = a 0) (hrec : ∀ j, q (j + 2) = a (j + 1) * q (j + 1) + q j)
    {i : ℕ} (hi : 1 ≤ i) :
    ∃ r : ℚ, r.den = q i ∧ i ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ 1 / ((q i : ℝ) * q (i + 1)) := by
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
  have hcon (j : ℕ) :
      (GenContFract.of x).dens j = (q j : ℝ) ∧ ∃ m : ℤ, (GenContFract.of x).nums j = m := by
    induction j using Nat.twoStepInduction with
    | zero => exact ⟨by simp [hq0], 0, by rw [zeroth_num_eq_h, hhead, Int.cast_zero]⟩
    | one =>
      refine ⟨by rw [first_den_eq (hpair 0), hq1], 1, ?_⟩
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
  have hpos : 0 < q i := hi.trans (hgrow i)
  let r : ℚ := Rat.mk' m (q i) hpos.ne' (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have hconv : (GenContFract.of x).convs i = (r : ℝ) := by
    rw [conv_eq_num_div_den, hd, hm, Rat.cast_def]
  refine ⟨r, rfl, hgrow i, abs_sub_pos.mpr (hirr.ne_rat r), ?_⟩
  have herror := abs_sub_convs_le (hinf i)
  rw [hconv, hd, hd'] at herror
  exact herror

/-- **Convergent error after a partial quotient one.** Let $x$ be a real number whose continued
fraction expansion has integer part $0$ and partial denominators $a_0, a_1, a_2, \ldots$, which are
natural numbers, and let $(q_j)_{j \ge 0}$ be natural numbers with $q_0 = 1$, $q_1 = a_0$ and
$q_{j+2} = a_{j+1} q_{j+1} + q_j$ for all $j \ge 0$. Let $p \ge 1$, $\beta$ and $\omega \ge 1$ be
natural numbers with $a_p = 1$ and $a_{p+1} = \omega q_p^\beta$. Then there is a rational number $r$
whose denominator in lowest terms is $q_{p+1}$, with $q_{p+1} \ge p + 1$ and
$$0 < |x - r| \le \frac{2^\beta}{\omega\, q_{p+1}^{2+\beta}}.$$

Source: derived here. -/
public theorem exists_rat_den_eq_abs_sub_le_two_pow_of_partDens {x : ℝ} {a q : ℕ → ℕ}
    (hhead : (GenContFract.of x).h = 0)
    (hdigit : ∀ j, (GenContFract.of x).partDens.get? j = some (a j : ℝ))
    (hq0 : q 0 = 1) (hq1 : q 1 = a 0) (hrec : ∀ j, q (j + 2) = a (j + 1) * q (j + 1) + q j)
    {p β ω : ℕ} (hp : 1 ≤ p) (ha : a p = 1) (hω : 0 < ω) (hnext : a (p + 1) = ω * q p ^ β) :
    ∃ r : ℚ, r.den = q (p + 1) ∧ p + 1 ≤ r.den ∧ 0 < |x - (r : ℝ)| ∧
      |x - (r : ℝ)| ≤ (2 : ℝ) ^ β / ((ω : ℝ) * (r.den : ℝ) ^ (2 + β)) := by
  have ha1 (j : ℕ) : 1 ≤ a j := by exact_mod_cast of_one_le_get?_partDen (hdigit j)
  have hmono : Monotone q := monotone_nat_of_le_succ fun j => by
    cases j with
    | zero => rw [hq0, hq1]; exact ha1 0
    | succ j => rw [hrec]; nlinarith [ha1 (j + 1)]
  obtain ⟨r, hr, hri, hpos, herr⟩ :=
    exists_rat_den_eq_abs_sub_le_of_partDens hhead hdigit hq0 hq1 hrec (i := p + 1) (by omega)
  refine ⟨r, hr, hri, hpos, herr.trans ?_⟩
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hprev : q (p' + 1 + 1) ≤ 2 * q (p' + 1) := by
    rw [hrec, ha, one_mul, two_mul]
    exact Nat.add_le_add_left (hmono (by omega)) _
  have hnextN : ω * q (p' + 1 + 1) * q (p' + 1) ^ β ≤ q (p' + 1 + 1 + 1) := by
    rw [hrec (p' + 1), hnext, mul_right_comm]
    exact Nat.le_add_right _ _
  have hposR : (0 : ℝ) < q (p' + 1 + 1) := by
    exact_mod_cast (by omega : 0 < p' + 1 + 1).trans_le (hr ▸ hri)
  have hposNext : (0 : ℝ) < q (p' + 1 + 1 + 1) :=
    hposR.trans_le (by exact_mod_cast hmono (by omega))
  have hw : (0 : ℝ) < ω := by exact_mod_cast hω
  rw [hr, div_le_div_iff₀ (mul_pos hposR hposNext) (by positivity), one_mul, pow_add]
  have hpow : (q (p' + 1 + 1) : ℝ) ^ β ≤ (2 * (q (p' + 1) : ℝ)) ^ β := by
    gcongr
    exact_mod_cast hprev
  rw [mul_pow] at hpow
  have hnextR : (ω : ℝ) * q (p' + 1 + 1) * (q (p' + 1) : ℝ) ^ β ≤ q (p' + 1 + 1 + 1) := by
    exact_mod_cast hnextN
  calc
    _ ≤ (ω : ℝ) * ((q (p' + 1 + 1) : ℝ) ^ 2 * (2 ^ β * (q (p' + 1) : ℝ) ^ β)) := by
      gcongr
    _ = 2 ^ β * ((q (p' + 1 + 1) : ℝ) * ((ω : ℝ) * q (p' + 1 + 1) * (q (p' + 1) : ℝ) ^ β)) := by
      ring
    _ ≤ _ := by gcongr

end Convergents

end

end MetaMathlibExt
