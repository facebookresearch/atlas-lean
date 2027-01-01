/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Dynamics.EventuallyPeriodicSequence

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Decimal and base-`b` representation of real numbers

A sequence of digits `d : ℕ → Fin b` represents the real number
`Real.ofDigits d = ∑ i, d i * b ^ (-(i + 1))`, whose truncation to `n` digits is
`∑ i ∈ Finset.range n, Real.ofDigitsTerm d i`. Following Lebl, *Basic Analysis I*, §1.5, this
file proves that the represented number is the supremum of the truncations and lies within
`b ^ (-n)` above the `n`-th truncation, that for `2 ≤ b` every `x ∈ (0, 1]` has exactly one
representation whose truncations stay strictly below `x`, and that the digits of a number eventually
repeat exactly when the number is rational, with a period at most `q - 1` for a fraction `p / q`
with `q > 1`.
-/

open Filter Finset Topology

@[expose] public section

namespace MetaMathlibExt

/-- The tail `0.dₙdₙ₊₁…` of a digit sequence satisfies `b * tail n = dₙ + tail (n + 1)`. -/
private theorem decimal_mul_tail {b : ℕ} (d : ℕ → Fin b) (n : ℕ) :
    (b : ℝ) * Real.ofDigits (fun i => d (i + n)) =
      (d n : ℝ) + Real.ofDigits (fun i => d (i + (n + 1))) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Fin.pos (d 0)
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun i => d (i + n)) 1
  have hfun : (fun i => (fun i => d (i + n)) (i + 1)) = fun i => d (i + (n + 1)) := by
    funext i
    change d (i + 1 + n) = d (i + (n + 1))
    rw [show i + 1 + n = i + (n + 1) by omega]
  rw [hfun, Finset.sum_range_one, Real.ofDigitsTerm] at h
  rw [h]
  simp only [zero_add, pow_one]
  field_simp

/-- The truncations of a digit sequence increase. -/
private theorem decimal_monotone_sum {b : ℕ} (d : ℕ → Fin b) :
    Monotone fun n => ∑ i ∈ range n, Real.ofDigitsTerm d i :=
  monotone_nat_of_le_succ fun n => by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right Real.ofDigitsTerm_nonneg

/-- `b ^ n` times the truncation to `n` digits is a natural number. -/
private theorem decimal_exists_nat_mul_sum {b : ℕ} (d : ℕ → Fin b) (n : ℕ) :
    ∃ m : ℕ, (b : ℝ) ^ n * ∑ i ∈ range n, Real.ofDigitsTerm d i = m := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos (d 0)).ne'
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨b * m + d n, ?_⟩
    have h1 : (b : ℝ) ^ (n + 1) * ∑ i ∈ range n, Real.ofDigitsTerm d i = b * m := by
      rw [pow_succ, mul_comm _ (b : ℝ), mul_assoc, hm]
    rw [Finset.sum_range_succ, mul_add, h1, Real.ofDigitsTerm, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hb), mul_one]
    push_cast
    ring

/-- **Every digit sequence represents a number of $[0,1]$.** Let $b \ge 1$ be an integer and
let $(d_i)_{i \ge 0}$ be a sequence of digits $d_i \in \{0, 1, \dots, b-1\}$. Write
$D_n = \sum_{i=0}^{n-1} d_i\, b^{-(i+1)}$ for its truncation to $n$ digits ($D_0 = 0$) and
$x = \sum_{i=0}^{\infty} d_i\, b^{-(i+1)}$ for the number it represents. Then $x$ is the least
upper bound of $\{D_n : n \ge 0\}$, $0 \le x \le 1$, and $D_n \le x \le D_n + b^{-n}$ for every
$n \ge 0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, Proposition 1.5.1 (i),
§1.5, p. 44, states this for $b = 10$, where a digit sequence is said to represent the supremum of
its truncations; the extension is posed as an exercise in §1.5, Exercise 1.5.4, p. 48, for every
base $b \ge 2$. The case $b = 1$, where every digit is $0$, is derived here. The empty truncation
at index zero is included here. -/
theorem ofDigits_isLUB_range_sum_and_bounds {b : ℕ} (d : ℕ → Fin b) :
    IsLUB (Set.range fun n => ∑ i ∈ range n, Real.ofDigitsTerm d i) (Real.ofDigits d) ∧
      Real.ofDigits d ∈ Set.Icc 0 1 ∧
      ∀ n : ℕ, ∑ i ∈ range n, Real.ofDigitsTerm d i ≤ Real.ofDigits d ∧
        Real.ofDigits d ≤ ∑ i ∈ range n, Real.ofDigitsTerm d i + ((b : ℝ) ^ n)⁻¹ := by
  refine ⟨isLUB_of_tendsto_atTop (decimal_monotone_sum d)
      Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat,
    ⟨Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩, fun n => ?_⟩
  have h := Real.ofDigits_eq_sum_add_ofDigits d n
  have h0 := Real.ofDigits_nonneg fun i => d (i + n)
  have h1 := Real.ofDigits_le_one fun i => d (i + n)
  have hp : (0 : ℝ) ≤ ((b : ℝ) ^ n)⁻¹ := by positivity
  constructor
  · rw [h]
    exact le_add_of_nonneg_right (mul_nonneg hp h0)
  · rw [h]
    gcongr
    exact mul_le_of_le_one_right hp h1

/-- `b ^ (-n)` tends to zero for `b ≥ 2`. -/
private theorem decimal_tendsto_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => ((b : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb')

/-- **Unique representation with truncations strictly below the number.** Let $b \ge 2$ be an
integer and let $x \in (0, 1]$. There is exactly one sequence of digits
$d_i \in \{0, 1, \dots, b-1\}$ ($i \ge 0$) such that $x = \sum_{i=0}^{\infty} d_i\, b^{-(i+1)}$
and, writing $D_n = \sum_{i=0}^{n-1} d_i\, b^{-(i+1)}$ for the truncation to $n$ digits,
$D_n < x \le D_n + b^{-n}$ for every $n \ge 0$ (for $n = 0$ this says $0 < x \le 1$).

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, Proposition 1.5.1 (ii),
§1.5, p. 44, states this for $b = 10$; the extension is posed as an exercise in §1.5, Exercise
1.5.4, p. 48, for every base $b \ge 2$. -/
theorem existsUnique_ofDigits_eq_and_sum_lt_and_le {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) :
    ∃! d : ℕ → Fin b, Real.ofDigits d = x ∧ ∀ n : ℕ,
      ∑ i ∈ range n, Real.ofDigitsTerm d i < x ∧
        x ≤ ∑ i ∈ range n, Real.ofDigitsTerm d i + ((b : ℝ) ^ n)⁻¹ := by
  obtain ⟨hx0, hx1⟩ := hx
  -- `c n = ⌈b ^ n * x⌉ - 1` satisfies `c n < b ^ n * x ≤ c n + 1`.
  set c : ℕ → ℕ := fun n => ⌈(b : ℝ) ^ n * x⌉₊ - 1 with hc
  have hpos (n : ℕ) : 0 < (b : ℝ) ^ n * x := by positivity
  have hc1 (n : ℕ) : ((c n : ℕ) : ℝ) + 1 = ⌈(b : ℝ) ^ n * x⌉₊ := by
    have := Nat.ceil_pos.mpr (hpos n)
    simp only [hc]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
  have hclt (n : ℕ) : (c n : ℝ) < (b : ℝ) ^ n * x := by
    have := Nat.ceil_lt_add_one (hpos n).le
    rw [← hc1 n] at this
    linarith
  have hcle (n : ℕ) : (b : ℝ) ^ n * x ≤ c n + 1 := by
    rw [hc1 n]
    exact Nat.le_ceil _
  have hstep1 (n : ℕ) : b * c n ≤ c (n + 1) := by
    have h1 : ((b * c n : ℕ) : ℝ) < c (n + 1) + 1 := by
      push_cast
      have := hcle (n + 1)
      have := hclt n
      rw [pow_succ] at *
      nlinarith
    exact_mod_cast Nat.lt_add_one_iff.mp (by exact_mod_cast h1)
  have hstep2 (n : ℕ) : c (n + 1) < b * c n + b := by
    have h1 : (c (n + 1) : ℝ) < ((b * c n + b : ℕ) : ℝ) := by
      push_cast
      have := hclt (n + 1)
      have := hcle n
      rw [pow_succ] at *
      nlinarith
    exact_mod_cast h1
  have hc0 : c 0 = 0 := by
    have : ⌈x⌉₊ = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using hx1)) (Nat.one_le_ceil_iff.mpr hx0)
    change ⌈(b : ℝ) ^ 0 * x⌉₊ - 1 = 0
    rw [pow_zero, one_mul, this]
  let d : ℕ → Fin b := fun n => ⟨c (n + 1) - b * c n, by have := hstep1 n; have := hstep2 n; omega⟩
  have hD (n : ℕ) : ∑ i ∈ range n, Real.ofDigitsTerm d i = c n / (b : ℝ) ^ n := by
    induction n with
    | zero => simp [hc0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Real.ofDigitsTerm]
      simp only [d, Nat.cast_sub (hstep1 n)]
      push_cast
      field_simp
      ring
  have hcond (n : ℕ) : ∑ i ∈ range n, Real.ofDigitsTerm d i < x ∧
      x ≤ ∑ i ∈ range n, Real.ofDigitsTerm d i + ((b : ℝ) ^ n)⁻¹ := by
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    rw [hD n]
    constructor
    · rw [div_lt_iff₀ hbn]
      linarith [hclt n]
    · rw [show (c n : ℝ) / (b : ℝ) ^ n + ((b : ℝ) ^ n)⁻¹ = (c n + 1) / (b : ℝ) ^ n by
          field_simp, le_div_iff₀ hbn]
      linarith [hcle n]
  refine ⟨d, ⟨?_, hcond⟩, ?_⟩
  · -- The represented number and `x` lie within `b ^ (-n)` of each other for every `n`.
    have hle (n : ℕ) : |Real.ofDigits d - x| ≤ ((b : ℝ) ^ n)⁻¹ := by
      obtain ⟨h1, h2⟩ := (ofDigits_isLUB_range_sum_and_bounds d).2.2 n
      obtain ⟨h3, h4⟩ := hcond n
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have := ge_of_tendsto' (decimal_tendsto_inv_pow hb) hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · -- Two such sequences have the same truncations, hence the same digits.
    rintro e ⟨-, he⟩
    have htr (n : ℕ) : ∑ i ∈ range n, Real.ofDigitsTerm e i =
        ∑ i ∈ range n, Real.ofDigitsTerm d i := by
      have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
      obtain ⟨m, hm⟩ := decimal_exists_nat_mul_sum e n
      obtain ⟨m', hm'⟩ := decimal_exists_nat_mul_sum d n
      have key (S : ℝ) (k : ℕ) (hk : (b : ℝ) ^ n * S = k) (h1 : S < x)
          (h2 : x ≤ S + ((b : ℝ) ^ n)⁻¹) : (k : ℝ) < (b : ℝ) ^ n * x ∧
            (b : ℝ) ^ n * x ≤ k + 1 := by
        rw [← hk]
        constructor
        · exact mul_lt_mul_of_pos_left h1 hbn
        · calc (b : ℝ) ^ n * x ≤ (b : ℝ) ^ n * (S + ((b : ℝ) ^ n)⁻¹) :=
                mul_le_mul_of_nonneg_left h2 hbn.le
            _ = (b : ℝ) ^ n * S + 1 := by field_simp
      obtain ⟨k1, k2⟩ := key _ m hm (he n).1 (he n).2
      obtain ⟨k3, k4⟩ := key _ m' hm' (hcond n).1 (hcond n).2
      have hmm : m = m' := by
        have a : (m : ℝ) < m' + 1 := by linarith
        have a' : (m' : ℝ) < m + 1 := by linarith
        have b1 : m < m' + 1 := by exact_mod_cast a
        have b2 : m' < m + 1 := by exact_mod_cast a'
        omega
      subst hmm
      have := hm.trans hm'.symm
      exact mul_left_cancel₀ hbn.ne' this
    funext n
    have h := htr (n + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, htr n, add_right_inj,
      Real.ofDigitsTerm, Real.ofDigitsTerm] at h
    have hbn : ((b : ℝ) ^ (n + 1))⁻¹ ≠ 0 := by positivity
    have h' : ((e n : ℕ) : ℝ) = ((d n : ℕ) : ℝ) := mul_right_cancel₀ hbn h
    exact Fin.ext (by exact_mod_cast h')

/-- **The digits of a fraction $p/q$ repeat with period at most $q - 1$.** Let $b \ge 1$ be an
integer, let $p$ be an integer and $q > 1$ a natural number, and let
$(d_i)_{i \ge 0}$ be a sequence of digits $d_i \in \{0, 1, \dots, b-1\}$ with
$\sum_{i=0}^{\infty} d_i\, b^{-(i+1)} = p/q$. Then there are natural numbers $N$ and $P$ with
$1 \le P \le q - 1$ such that $d_n = d_{n+P}$ for every $n \ge N$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §1.5, Exercise 1.5.7
(posed as an exercise), p. 49, asks for this bound for every base-ten digit sequence representing
$p/q \in (0,1]$. Its extension to other bases and to $p/q = 0$ is derived here. -/
theorem exists_period_le_of_ofDigits_eq_div {b : ℕ} (d : ℕ → Fin b) {p : ℤ} {q : ℕ}
    (hq : 1 < q) (hx : Real.ofDigits d = p / q) :
    ∃ N P : ℕ, 0 < P ∧ P ≤ q - 1 ∧ ∀ n, N ≤ n → d n = d (n + P) := by
  -- `y n` is the number represented by the digits from the `n`-th on.
  set y : ℕ → ℝ := fun n => Real.ofDigits fun i => d (i + n) with hy
  have hy0 (n : ℕ) : 0 ≤ y n := Real.ofDigits_nonneg _
  have hy1 (n : ℕ) : y n ≤ 1 := Real.ofDigits_le_one _
  have hrec (n : ℕ) : (b : ℝ) * y n = d n + y (n + 1) := decimal_mul_tail d n
  have hdb (n : ℕ) : ((d n : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast (d n).isLt
  have hdn (n : ℕ) : (0 : ℝ) ≤ ((d n : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hA : ∃ n, y n = 0
  · -- From a zero tail on, every digit is `0`.
    obtain ⟨n₀, hn₀⟩ := hA
    have hz (m : ℕ) : y (n₀ + m) = 0 ∧ (d (n₀ + m) : ℕ) = 0 := by
      induction m with
      | zero =>
        rw [add_zero]
        refine ⟨hn₀, ?_⟩
        have := hrec n₀
        rw [hn₀, mul_zero] at this
        have := hy0 (n₀ + 1)
        have h0 : ((d n₀ : ℕ) : ℝ) = 0 := by linarith [hdn n₀]
        exact_mod_cast h0
      | succ m ih =>
        have h := hrec (n₀ + m)
        rw [ih.1, mul_zero] at h
        have hy' : y (n₀ + (m + 1)) = 0 := by
          rw [← add_assoc]; linarith [hy0 (n₀ + m + 1), hdn (n₀ + m)]
        refine ⟨hy', ?_⟩
        have h2 := hrec (n₀ + (m + 1))
        rw [hy', mul_zero] at h2
        have h0 : ((d (n₀ + (m + 1)) : ℕ) : ℝ) = 0 := by
          linarith [hy0 (n₀ + (m + 1) + 1), hdn (n₀ + (m + 1))]
        exact_mod_cast h0
    refine ⟨n₀, 1, one_pos, by omega, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact Fin.ext ((hz m).2.trans ((hz (m + 1)).2).symm)
  push Not at hA
  by_cases hB : ∃ n, y n = 1
  · -- From a tail equal to `1` on, every digit is `b - 1`.
    obtain ⟨n₀, hn₀⟩ := hB
    have hz (m : ℕ) : y (n₀ + m) = 1 ∧ ((d (n₀ + m) : ℕ) : ℝ) + 1 = b := by
      induction m with
      | zero =>
        rw [add_zero]
        refine ⟨hn₀, ?_⟩
        have := hrec n₀
        rw [hn₀, mul_one] at this
        linarith [hy1 (n₀ + 1), hdb n₀]
      | succ m ih =>
        have h := hrec (n₀ + m)
        rw [ih.1, mul_one] at h
        have hy' : y (n₀ + (m + 1)) = 1 := by
          rw [← add_assoc]; linarith [hy1 (n₀ + m + 1), hdb (n₀ + m)]
        refine ⟨hy', ?_⟩
        have h2 := hrec (n₀ + (m + 1))
        rw [hy', mul_one] at h2
        linarith [hy1 (n₀ + (m + 1) + 1), hdb (n₀ + (m + 1))]
    refine ⟨n₀, 1, one_pos, by omega, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := (hz m).2
    have h2 := (hz (m + 1)).2
    rw [← add_assoc] at h2
    exact Fin.ext (by exact_mod_cast (by linarith : ((d (n₀ + m) : ℕ) : ℝ) = d (n₀ + m + 1)))
  push Not at hB
  -- Otherwise every tail lies in `(0, 1)`, so the next digit and tail depend only on the tail.
  have hylt (n : ℕ) : 0 < y n ∧ y n < 1 :=
    ⟨lt_of_le_of_ne (hy0 n) (hA n).symm, lt_of_le_of_ne (hy1 n) (hB n)⟩
  have hdet (i j : ℕ) (h : y i = y j) : d i = d j ∧ y (i + 1) = y (j + 1) := by
    have hfl (n : ℕ) : ⌊(b : ℝ) * y n⌋₊ = (d n : ℕ) := by
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (hy0 n)), hrec n]
      constructor <;> linarith [hylt (n + 1)]
    have hd : d i = d j := Fin.ext (by rw [← hfl i, ← hfl j, h])
    refine ⟨hd, ?_⟩
    have hi := hrec i
    have hj := hrec j
    rw [h, hd] at hi
    linarith
  -- `q * y n` is an integer in `[1, q - 1]`.
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hint (n : ℕ) : ∃ z : ℤ, (q : ℝ) * y n = z := by
    induction n with
    | zero =>
      refine ⟨p, ?_⟩
      simp only [hy, add_zero]
      rw [hx]
      field_simp
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨b * z - q * (d n : ℕ), ?_⟩
      push_cast
      rw [← hz]
      linear_combination (-(q : ℝ)) * hrec n
  choose z hz using hint
  have hzmem (n : ℕ) : z n ∈ Finset.Icc (1 : ℤ) (q - 1) := by
    obtain ⟨h0, h1⟩ := hylt n
    have a : (0 : ℝ) < z n := by rw [← hz n]; positivity
    have a' : (z n : ℝ) < q := by rw [← hz n]; nlinarith
    have b1 : (0 : ℤ) < z n := by exact_mod_cast a
    have b2 : z n < (q : ℤ) := by exact_mod_cast a'
    rw [Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc (1 : ℤ) (q - 1)).card < (range q).card := by
    rw [Int.card_Icc, Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, hzij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := z) (fun n _ => hzmem n)
  rw [Finset.mem_range] at hi hj
  -- Equal tails at `i < j` force period `j - i`.
  have main (i j : ℕ) (hz' : z i = z j) (m : ℕ) : y (i + m) = y (j + m) := by
    induction m with
    | zero =>
      have : (q : ℝ) * y i = q * y j := by rw [hz i, hz j, hz']
      simpa using mul_left_cancel₀ hqR.ne' this
    | succ m ih => exact (hdet _ _ ih).2
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, j - i, by omega, by omega, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := (hdet _ _ (main i j hzij m)).1
    rwa [show i + m + (j - i) = j + m by omega]
  · refine ⟨j, i - j, by omega, by omega, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := (hdet _ _ (main j i hzij.symm m)).1
    rwa [show j + m + (i - j) = i + m by omega]

/-- **The digits of a rational number eventually repeat.** Let $b \ge 1$ be an integer and let
$(d_i)_{i \ge 0}$ be a sequence of digits $d_i \in \{0, 1, \dots, b-1\}$ whose represented number
$\sum_{i=0}^{\infty} d_i\, b^{-(i+1)}$ is rational. Then there are natural numbers $N$ and
$P > 0$ such that $d_n = d_{n+P}$ for every $n \ge N$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3,
Proposition 1.5.3, §1.5, p. 47, states this for $b = 10$ and a
rational number in $(0, 1]$, with digits numbered from $1$. The other bases and the number $0$
are derived here. -/
theorem isEventuallyPeriodic_of_ofDigits_eq_ratCast {b : ℕ} (d : ℕ → Fin b) {r : ℚ}
    (hx : Real.ofDigits d = r) : IsEventuallyPeriodic d := by
  obtain ⟨N, P, hP, -, h⟩ := exists_period_le_of_ofDigits_eq_div d (p := 2 * r.num)
    (q := 2 * r.den) (by have := r.pos; omega) (by
      rw [hx]
      push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]
      exact_mod_cast (Rat.num_div_den r).symm)
  exact .of_witness hP fun n hn => (h n hn).symm

/-- **Eventually repeating digits represent a rational number.** Let $b \ge 1$ be an integer
and let $(d_i)_{i \ge 0}$ be a sequence of digits $d_i \in \{0, 1, \dots, b-1\}$. If there are
natural numbers $N$ and $P > 0$ with $d_n = d_{n+P}$ for every $n \ge N$, then the number
$\sum_{i=0}^{\infty} d_i\, b^{-(i+1)}$ it represents is rational.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §1.5, Exercise 1.5.2
(posed as an exercise), p. 48 (converse of Proposition 1.5.3), asks for this implication for
decimal expansions in $(0,1]$. Its extension to other bases and to the value $0$ is derived here. -/
theorem exists_ofDigits_eq_ratCast_of_isEventuallyPeriodic {b : ℕ} (d : ℕ → Fin b)
    (h : IsEventuallyPeriodic d) : ∃ r : ℚ, Real.ofDigits d = r := by
  obtain ⟨P, N, hP, hperiod⟩ := h.witness_spec
  -- Truncations are rational.
  have hrat (e : ℕ → Fin b) (n : ℕ) :
      ∃ r : ℚ, ∑ i ∈ range n, Real.ofDigitsTerm e i = r :=
    ⟨∑ i ∈ range n, ((e i : ℕ) : ℚ) * ((b : ℚ) ^ (i + 1))⁻¹, by
      push_cast [Real.ofDigitsTerm]
      rfl⟩
  rcases Nat.lt_or_ge b 2 with hb | hb
  · -- In base `1` every digit is `0`.
    refine ⟨0, ?_⟩
    have hterm (i : ℕ) : Real.ofDigitsTerm d i = 0 := by
      have : (d i : ℕ) = 0 := by have := (d i).isLt; omega
      simp [Real.ofDigitsTerm, this]
    simp [Real.ofDigits, hterm]
  -- The tail from `N` on is periodic, so it solves `y = S + b ^ (-P) * y` with `S` rational.
  set e : ℕ → Fin b := fun i => d (i + N) with he
  have hper : (fun i => e (i + P)) = e := by
    funext i
    simp only [he]
    rw [show i + P + N = i + N + P by omega]
    exact hperiod (i + N) (by omega)
  have hy := Real.ofDigits_eq_sum_add_ofDigits e P
  rw [hper] at hy
  obtain ⟨s, hs⟩ := hrat e P
  have hbP : (1 : ℝ) < (b : ℝ) ^ P := one_lt_pow₀ (by exact_mod_cast hb) hP.ne'
  have hyv : Real.ofDigits e = ((b : ℝ) ^ P) * s / ((b : ℝ) ^ P - 1) := by
    rw [eq_div_iff (by linarith)]
    have hne : ((b : ℝ) ^ P) ≠ 0 := by positivity
    rw [← hs]
    field_simp at hy ⊢
    linarith
  have hx := Real.ofDigits_eq_sum_add_ofDigits d N
  obtain ⟨t, ht⟩ := hrat d N
  refine ⟨t + ((b : ℚ) ^ N)⁻¹ * ((b : ℚ) ^ P * s / ((b : ℚ) ^ P - 1)), ?_⟩
  rw [hx, ht, show (fun i => d (i + N)) = e from rfl, hyv]
  push_cast
  rfl

open Classical in
/-- **Irrationality of the decimal with ones at triangular positions.** Let $(d_i)_{i \ge 0}$ be the
sequence of decimal digits with $d_i = 1$ when $2(i + 1) = k(k+1)$ for some natural number
$k$, that is, when $i + 1$ is a triangular number, and $d_i = 0$ otherwise, so that the
number it represents reads $0.1010010001\ldots$. Then the number
$\sum_{i=0}^{\infty} d_i\, 10^{-(i+1)}$ is irrational.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3,
Example 1.5.4, §1.5, p. 48. -/
theorem irrational_ofDigits_triangular (d : ℕ → Fin 10)
    (hd : ∀ i, d i = if ∃ k, 2 * (i + 1) = k * (k + 1) then 1 else 0) :
    Irrational (Real.ofDigits d) := by
  rintro ⟨r, hr⟩
  obtain ⟨P, N, hP, h⟩ := (isEventuallyPeriodic_of_ofDigits_eq_ratCast d hr.symm).witness_spec
  -- The digit at the triangular number `T = k (k + 1) / 2` with `k = N + P` is `1`, but the
  -- digit `P` places later lies strictly between `T` and the next triangular number.
  set k := N + P with hk
  obtain ⟨T, hT⟩ : ∃ T, 2 * T = k * (k + 1) :=
    ⟨k * (k + 1) / 2, (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k))⟩
  have hTk : k ≤ T := by nlinarith
  have h1 : d (T - 1) = 1 := by
    have hex : ∃ k', 2 * (T - 1 + 1) = k' * (k' + 1) :=
      ⟨k, by rw [show T - 1 + 1 = T by omega, hT]⟩
    rw [hd]
    simp only [hex, ↓reduceIte]
  have h0 : d (T - 1 + P) = 0 := by
    have hne : ¬∃ m, 2 * (T - 1 + P + 1) = m * (m + 1) := by
      rintro ⟨m, hm⟩
      rw [show T - 1 + P + 1 = T + P by omega] at hm
      rcases Nat.lt_or_ge k m with hkm | hkm
      · have : (k + 1) * (k + 2) ≤ m * (m + 1) := Nat.mul_le_mul hkm (by omega)
        nlinarith
      · have : m * (m + 1) ≤ k * (k + 1) := Nat.mul_le_mul hkm (by omega)
        nlinarith
    rw [hd]
    simp only [hne, ↓reduceIte]
  have := h (T - 1) (by omega)
  rw [h1, h0] at this
  exact absurd this (by decide)

end MetaMathlibExt
