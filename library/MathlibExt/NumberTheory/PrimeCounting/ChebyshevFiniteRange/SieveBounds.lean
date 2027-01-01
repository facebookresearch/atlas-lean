/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevFiniteRange.LcmBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-range bounds for Chebyshev's functions, from a sieve

Let $\theta(v)=\sum_{p\le v}\log p$ and $\psi(v)=\sum_{n\le v}\Lambda(n)$ be Chebyshev's functions
(`Chebyshev.theta` and `Chebyshev.psi`).

* `abs_psi_sub_floor_le_mul_self`: $|\psi(v)-\lfloor v\rfloor|\le0.0015\,v$ for
  $2^{20}\le v<2^{27}$.
* `theta_linear_bounds`: $0.9969\,v\le\theta(v)\le1.0015\,v$ for $2^{20}\le v<2^{27}$.
* `theta_two_pow_24_bounds`: $16771638\le\theta(2^{24})\le16772757$.

Nothing is stated here for $v\ge2^{27}$.

## Comparison with the other explicit bounds

* `MetaMathlibExt.chebyshev_theta_explicit_bounds` bounds $\theta(x)$ for every $x>1$, with leading
  terms $Ax$ and $\frac65Ax$, where $0.921<A<0.922$, and
  `MetaMathlibExt.ExplicitPrimeEstimates.theta_bounds` is its numerical form, with leading terms
  $0.921x$ and $1.107x$.
* `MetaMathlibExt.ExplicitPrimeEstimates.theta_bounds_of_65536_le` states
  $0.91x\le\theta(x)\le1.11x$ for every $x\ge65536$.
* On $[2^{20},2^{27})$ `theta_linear_bounds` implies each of these three; outside that range only
  they apply.
* `MetaMathlibExt.ExplicitPrimeEstimates.le_theta_4096` is the bound $3400\le\theta(4096)$, at a
  point outside the ranges here.
-/

namespace MetaMathlibExt.ChebyshevFiniteRange

open Finset Real
open Chebyshev (psi theta)

/-! ### The sieve

A `Stage` at $n$ holds integer bounds `l` and `r` with $l\le20480000000\,\theta(n)\le r$, and the
estimate $|\psi(v)-\lfloor v\rfloor|\le0.0015v$ on $[a,n)$ for the $v\ge2^{20}$ with
$c\le\psi(v)-\theta(v)\le d$. A stage at $n$ extends to $n+32kw$ (`grow`) if some conditions on
natural numbers hold, which `decide +kernel` checks. Under them one natural number,
`composites h len s`, marks the composite numbers among the odd integers $2(h+i)+1$ with $i<len$,
one bit for each; `test` counts its zero bits in each of the $k$ steps of $32w$ integers.
-/

/-- `Nat.log2 z`, by a binary search of `k` steps on the exponent, which the kernel runs quickly. -/
private def fastLog2 : ℕ → ℕ → ℕ
  | 0, z => z.log2
  | k + 1, z =>
    let t := 2 ^ k
    if 2 ^ t ≤ z then fastLog2 k (z / 2 ^ t) + t else fastLog2 k z

private lemma fastLog2_eq (k z : ℕ) : fastLog2 k z = z.log2 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [fastLog2]
    split
    · rename_i h
      rw [ih]
      have hz : 0 < z := lt_of_lt_of_le (by positivity) h
      have hd := Nat.div_pos h (by positivity)
      symm
      rw [Nat.log2_eq_iff hz.ne', pow_add, Nat.add_right_comm _ (2 ^ k) 1, pow_add _ _ (2 ^ k)]
      exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mp (Nat.log2_self_le hd.ne'),
        (Nat.div_lt_iff_lt_mul (by positivity)).mp Nat.lt_log2_self⟩
    · apply ih

/-- The number with the `m` set bits `0`, `p`, `2 * p`, …, `(m - 1) * p`, for `0 < p`. -/
private def series (p m : ℕ) := (2 ^ (p * m) - 1) / (2 ^ p - 1)

private lemma series_digit {p m j : ℕ} (hp : 0 < p) (hj : j < m) :
    series p m / 2 ^ (p * j) % 2 ^ p = 1 := by
  have h2 : 2 ≤ 2 ^ p := (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hp)
  have hpos : 0 < 2 ^ p := by positivity
  rw [series, pow_mul, pow_mul, ← Nat.geomSum_eq h2]
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ', pow_zero, add_comm]
    simp only [pow_succ, ← sum_mul]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt h2, zero_add]
      exact ih (by omega)

private lemma series_bit {p m i : ℕ} (hp : 0 < p) (hi : i < p * m) :
    (series p m).testBit i = true ↔ p ∣ i := by
  have hj := (Nat.div_lt_iff_lt_mul hp).mpr (show i < m * p by rwa [mul_comm])
  have hd := congrArg (fun z : ℕ => z.testBit (i % p)) (series_digit hp hj)
  simp only [Nat.testBit_mod_two_pow, Nat.mod_lt i hp, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.mod_add_div] at hd
  rw [hd, ← show 2 ^ 0 = (1 : ℕ) by decide, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm.trans Nat.dvd_iff_mod_eq_zero.symm

/-- Bit `i < len` of `mark p h len` is set exactly when `p ∣ 2 * (h + i) + 1`, for odd `p > 1`. -/
private def mark (p h len : ℕ) :=
  2 ^ (p * (len / p + 2) - (h + (p + 1) / 2) % p) / (2 ^ p - 1)

private lemma mark_eq {p : ℕ} (hp : 1 < p) (h len : ℕ) :
    mark p h len = series p (len / p + 2) >>> ((h + (p + 1) / 2) % p) := by
  have hs : (h + (p + 1) / 2) % p ≤ p * (len / p + 2) :=
    (Nat.mod_lt _ (by omega)).le.trans (Nat.le_mul_of_pos_right p (Nat.succ_pos _))
  have h3 : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hd : 2 ^ p - 1 ∣ 2 ^ (p * (len / p + 2)) - 1 := by
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (2 ^ p) 1 (len / p + 2)
  have hq : 2 ^ (p * (len / p + 2)) / (2 ^ p - 1) = series p (len / p + 2) := by
    have h1 : 2 ^ (p * (len / p + 2)) = (2 ^ p - 1) * series p (len / p + 2) + 1 := by
      rw [series, Nat.mul_div_cancel' hd, Nat.sub_add_cancel (Nat.one_le_two_pow)]
    rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show 1 < 2 ^ p - 1 by omega), add_zero]
  rw [Nat.shiftRight_eq_div_pow, ← hq, Nat.div_div_eq_div_mul, ← Nat.pow_sub_mul_pow 2 hs,
    Nat.mul_div_mul_right _ _ (by positivity), mark]

private lemma mark_bit {p i len : ℕ} (hp : 1 < p) (ho : p % 2 = 1) (hi : i < len) (h : ℕ) :
    (mark p h len).testBit i = true ↔ p ∣ 2 * (h + i) + 1 := by
  have hm := Nat.mod_lt (h + (p + 1) / 2) (show 0 < p by omega)
  have hl := Nat.lt_mul_div_succ len (show 0 < p by omega)
  rw [mark_eq hp, Nat.testBit_shiftRight, series_bit (by omega) (by rw [mul_add] at hl ⊢; omega),
    Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod, ← Nat.dvd_iff_mod_eq_zero,
    ← (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)).dvd_mul_left,
    show 2 * (h + (p + 1) / 2 + i) = 2 * (h + i) + 1 + p by omega, Nat.dvd_add_left dvd_rfl]

/-- The union of the marks of the odd `p`, `3 ≤ p ≤ 2 * s + 1`, at most `107` or prime to `107!`. -/
private def composites (h len : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    bif Nat.ble (2 * s + 3) 107 || Nat.beq (Nat.gcd (2 * s + 3) (Nat.factorial 107)) 1 then
      mark (2 * s + 3) h len ||| composites h len s
    else composites h len s

private lemma composites_bit {i len : ℕ} (hi : i < len) (h s : ℕ) :
    (composites h len s).testBit i = true ↔
      ∃ j < s, (2 * j + 3 ≤ 107 ∨ Nat.gcd (2 * j + 3) (Nat.factorial 107) = 1) ∧
        2 * j + 3 ∣ 2 * (h + i) + 1 := by
  induction s with
  | zero => simp [composites]
  | succ s ih =>
    rw [composites, Nat.exists_lt_succ_right, ← ih]
    cases hc : Nat.ble (2 * s + 3) 107 || Nat.beq (Nat.gcd (2 * s + 3) (Nat.factorial 107)) 1
    · rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, Nat.ble_eq,
        Nat.beq_eq] at hc
      simp [hc.1, hc.2]
    · rw [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
      rw [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, mark_bit (by omega) (by omega) hi,
        or_comm]
      simp only [hc, true_and]

private lemma composite_iff {h i len s : ℕ} (hi : i < len) (hs : s < h)
    (hb : 2 * (h + len) < (2 * s + 3) ^ 2) :
    (composites h len s).testBit i = true ↔ ¬(2 * (h + i) + 1).Prime := by
  rw [composites_bit hi]
  constructor
  · rintro ⟨j, hj, -, hd⟩ hp
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · intro hn
    obtain ⟨hp, hd⟩ := (⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩ :
      (2 * (h + i) + 1).minFac.Prime ∧ (2 * (h + i) + 1).minFac ∣ 2 * (h + i) + 1)
    have hsq : (2 * (h + i) + 1).minFac ^ 2 < (2 * s + 3) ^ 2 :=
      (Nat.minFac_sq_le_self (by omega) hn).trans_lt (by omega)
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by omega) hsq
    generalize (2 * (h + i) + 1).minFac = p at hp hd hlt
    have h2 : p ≠ 2 := by rintro rfl; omega
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have := hp.two_le
    refine ⟨(p - 3) / 2, by omega, ?_, by rwa [show 2 * ((p - 3) / 2) + 3 = p by omega]⟩
    rw [show 2 * ((p - 3) / 2) + 3 = p by omega]
    exact or_iff_not_imp_left.mpr fun hn => hp.coprime_factorial_of_lt (by omega)

/-- The number of set bits of `x` at the positions `16 * i` with `i < len`, for `len < 65535`. -/
private def count (len x : ℕ) := (x &&& series 16 len) % 65535

private lemma series_lt (p m : ℕ) : series p m < 2 ^ (p * m) :=
  (Nat.div_le_self _ _).trans_lt (Nat.sub_lt (by positivity) one_pos)

private lemma and_series (x k : ℕ) : x &&& series 16 k =
    ∑ i ∈ range k, (if x.testBit (16 * i) then 1 else 0) * 65536 ^ i := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    have hs : series 16 (k + 1) = 2 ^ (16 * k) * 1 ||| series 16 k := by
      rw [← Nat.two_pow_add_eq_or_of_lt (series_lt 16 k), mul_one, series, series, pow_mul, pow_mul,
        ← Nat.geomSum_eq (by decide), ← Nat.geomSum_eq (by decide), sum_range_succ, add_comm]
    rw [hs, mul_one, Nat.and_or_distrib_left, Nat.and_two_pow, mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.and_le_right.trans_lt (series_lt 16 k)), ih,
      sum_range_succ, add_comm, pow_mul, mul_comm]
    cases x.testBit (16 * k) <;> simp

private lemma count_eq {len : ℕ} (hl : len < 65535) (x : ℕ) :
    count len x = ∑ i ∈ range len, if x.testBit (16 * i) then 1 else 0 := by
  have hm (i : ℕ) : ((if x.testBit (16 * i) then 1 else 0) * 65536 ^ i) % 65535 =
      (if x.testBit (16 * i) then 1 else 0) % 65535 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    simp
  have hs : (∑ i ∈ range len, if x.testBit (16 * i) then 1 else 0) ≤ len :=
    (sum_le_card_nsmul _ _ 1 fun i _ => by split <;> simp).trans (by simp)
  rw [count, and_series, sum_nat_mod, sum_congr rfl fun i _ => hm i, ← sum_nat_mod,
    Nat.mod_eq_of_lt (hs.trans_lt hl)]

/-- The number of set bits of `x` at the positions below `16 * w`, for `w < 65535`. -/
private def pop (w x : ℕ) := ((List.range 16).map fun r => count w (x >>> r)).sum

private lemma grid (f : ℕ → ℕ) (w : ℕ) :
    ∑ r ∈ range 16, ∑ i ∈ range w, f (r + 16 * i) = ∑ i ∈ range (16 * w), f i := by
  induction w with
  | zero => simp
  | succ w ih =>
    simp only [sum_range_succ (n := w), sum_add_distrib, ih]
    rw [Nat.mul_succ, sum_range_add f (16 * w) 16]
    apply congrArg ((∑ i ∈ range (16 * w), f i) + ·)
    exact sum_congr rfl fun i _ => by rw [add_comm i]

private lemma pop_eq {w : ℕ} (hw : w < 65535) (x : ℕ) :
    pop w x = ∑ i ∈ range (16 * w), if x.testBit i then 1 else 0 := by
  rw [pop, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [count_eq hw, Nat.testBit_shiftRight]
  exact grid (fun i => if x.testBit i then 1 else 0) w

private lemma theta_sub {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    theta ((2 * (h + m) : ℕ) : ℝ) - theta ((2 * h : ℕ) : ℝ) =
      ∑ i ∈ range m, if (2 * (h + i) + 1).Prime then log ((2 * (h + i) + 1 : ℕ) : ℝ) else 0 := by
  have ht (n : ℕ) : theta n = ∑ i ∈ range (n + 1), if i.Prime then log i else 0 := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, sum_filter,
      show Icc 0 n = range (n + 1) by ext; simp]
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : ¬(2 * (h + m) + 1 + 1).Prime := fun hp => by
      have := hp.eq_one_or_self_of_dvd 2 (by omega)
      omega
    rw [sum_range_succ, ← ih, show 2 * (h + (m + 1)) = 2 * (h + m) + 1 + 1 by ring, ht,
      ht (2 * (h + m)), sum_range_succ _ (2 * (h + m) + 1 + 1), ite_eq_right hn,
      sum_range_succ _ (2 * (h + m) + 1)]
    ring

private lemma theta_inc {h m q : ℕ} (hh : 1 ≤ h)
    (hq : q = ∑ i ∈ range m, if (2 * (h + i) + 1).Prime then 1 else 0) :
    (q : ℝ) * log ((2 * h : ℕ) : ℝ) ≤
      theta ((2 * (h + m) : ℕ) : ℝ) - theta ((2 * h : ℕ) : ℝ) ∧
    theta ((2 * (h + m) : ℕ) : ℝ) - theta ((2 * h : ℕ) : ℝ) ≤
      q * log ((2 * (h + m) : ℕ) : ℝ) := by
  rw [theta_sub hh, hq, Nat.cast_sum, sum_mul, sum_mul]
  constructor <;> refine sum_le_sum fun i hi => ?_ <;>
    have h := mem_range.mp hi <;> split <;>
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, le_refl] <;> apply log_le_log <;>
    exact_mod_cast (by omega : _)

/-- The scale of the integer bounds for `θ`. -/
private def base := 20480000000

/-- The base-two logarithm of `n ^ 2048`, rounded down. -/
private def lg (n : ℕ) := fastLog2 17 (n ^ 2048)

/-- A lower bound for `base * log n`, for `0 < n`. -/
private def lo (n : ℕ) := 6931471 * lg n

/-- An upper bound for `base * log n`, for `0 < n`. -/
private def hi (n : ℕ) := 6931472 * (lg n + 1)

private lemma logs {n : ℕ} (hn : 0 < n) :
    (lo n : ℝ) ≤ base * log n ∧ (base : ℝ) * log n ≤ hi n := by
  have ha := Nat.log2_self_le (show n ^ 2048 ≠ 0 by positivity)
  have hb := Nat.lt_log2_self (n := n ^ 2048)
  have hlo := log_le_log (by positivity : (0 : ℝ) < 2 ^ (n ^ 2048).log2)
    (show (2 : ℝ) ^ (n ^ 2048).log2 ≤ n ^ 2048 by exact_mod_cast ha)
  have hhi := log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2048)
    (show (n : ℝ) ^ 2048 ≤ 2 ^ ((n ^ 2048).log2 + 1) by exact_mod_cast hb.le)
  rw [log_pow, log_pow] at hlo hhi
  simp only [lo, hi, lg, fastLog2_eq, base]
  push_cast at hlo hhi ⊢
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) (n ^ 2048).log2)]
  · linarith only [hhi, mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (by positivity : (0 : ℝ) ≤ (n ^ 2048).log2 + 1)]

/-- The check of `k` steps of `32 * w` integers from `2 * h`, whose odd composites `z` marks. -/
private def test (w c d l' r' : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, l, r => decide (l' ≤ l ∧ r ≤ r')
  | k + 1, z, h, l, r =>
    let g := h + 16 * w
    let q := 16 * w - pop w (z % 2 ^ (16 * w))
    let u := l + q * lo (2 * h)
    let v := r + q * hi (2 * g)
    decide (2 * g ≤ 2 ^ 20 ∨
      (9985 * (2 * g) * base ≤ 10000 * (l + c * base) ∧
        10000 * (v + d * base) ≤ 10015 * (2 * h) * base)) &&
      test w c d l' r' k (z >>> (16 * w)) g u v

/-- The bounds `l ≤ base * θ(a) ≤ r`. -/
private def within (a l r : ℕ) : Prop :=
  (l : ℝ) ≤ base * theta a ∧ (base : ℝ) * theta a ≤ r

/-- `|ψ(v) - ⌊v⌋| ≤ 0.0015 v` for the `v ≥ 2 ^ 20` in `[a, b)` with `c ≤ ψ(v) - θ(v) ≤ d`. -/
private def good (a b c d : ℕ) : Prop :=
  ∀ v : ℝ, (2 : ℝ) ^ 20 ≤ v → a ≤ v → v < b → (c : ℝ) ≤ psi v - theta v →
    psi v - theta v ≤ d → |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.0015 * v

private lemma step_count {w z h : ℕ} (hw : w < 65535)
    (hz : ∀ i < 16 * w, z.testBit i = true ↔ ¬(2 * (h + i) + 1).Prime) :
    16 * w - pop w (z % 2 ^ (16 * w)) =
      ∑ i ∈ range (16 * w), if (2 * (h + i) + 1).Prime then 1 else 0 := by
  rw [pop_eq hw]
  have he : (∑ i ∈ range (16 * w), if (2 * (h + i) + 1).Prime then 1 else 0) +
      (∑ i ∈ range (16 * w), if (z % 2 ^ (16 * w)).testBit i then 1 else 0) = 16 * w := by
    rw [← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h : (2 * (h + i) + 1).Prime <;> simp [Nat.testBit_mod_two_pow, hi', hz i hi', h]
  omega

private lemma within_next {h m q l r : ℕ} (hh : 1 ≤ h)
    (hq : q = ∑ i ∈ range m, if (2 * (h + i) + 1).Prime then 1 else 0) (hb : within (2 * h) l r) :
    within (2 * (h + m)) (l + q * lo (2 * h)) (r + q * hi (2 * (h + m))) := by
  obtain ⟨hl, hr⟩ := hb
  obtain ⟨hi₁, hi₂⟩ := theta_inc hh hq
  have hbase : 0 ≤ (base : ℝ) := by positivity
  have hp := Nat.cast_nonneg (α := ℝ) q
  unfold within
  rw [Nat.cast_add l, Nat.cast_add r, Nat.cast_mul q, Nat.cast_mul q]
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left hi₁ hbase,
      mul_le_mul_of_nonneg_left (logs (by omega : 0 < 2 * h)).1 hp]
  · linarith only [hr, mul_le_mul_of_nonneg_left hi₂ hbase,
      mul_le_mul_of_nonneg_left (logs (by omega : 0 < 2 * (h + m))).2 hp]

private lemma good_of_bounds {a b c d l r : ℕ}
    (hl : (l : ℝ) ≤ base * theta a) (hr : (base : ℝ) * theta b ≤ r)
    (h : b ≤ 2 ^ 20 ∨ (9985 * b * base ≤ 10000 * (l + c * base) ∧
      10000 * (r + d * base) ≤ 10015 * a * base)) : good a b c d := by
  intro v hv ha hb hc hd
  rcases h with h | h
  · exact (not_lt_of_ge ((show (b : ℝ) ≤ 2 ^ 20 by exact_mod_cast h).trans hv) hb).elim
  have h₁ := (Nat.cast_le (α := ℝ)).mpr h.1
  have h₂ := (Nat.cast_le (α := ℝ)).mpr h.2
  have hfa : (a : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast Nat.le_floor ha
  have hfb := Nat.floor_le ((Nat.cast_nonneg (α := ℝ) a).trans ha)
  unfold base at h₁ h₂ hl hr
  push_cast at h₁ h₂ hl hr
  rw [abs_le]
  constructor
  · linarith only [hl, h₁, hc, hb, hfb, Chebyshev.theta_mono ha]
  · linarith only [hr, h₂, hd, ha, hfa, Chebyshev.theta_mono hb.le]

private lemma test_sound {w c d l' r' k z h l r : ℕ} (hw : w < 65535) (hh : 1 ≤ h)
    (hz : ∀ i < k * (16 * w), z.testBit i = true ↔ ¬(2 * (h + i) + 1).Prime)
    (hb : within (2 * h) l r) (hc : test w c d l' r' k z h l r = true) :
    within (2 * (h + k * (16 * w))) l' r' ∧ good (2 * h) (2 * (h + k * (16 * w))) c d := by
  induction k generalizing z h l r with
  | zero =>
    simp only [test, decide_eq_true_eq] at hc
    rw [zero_mul, add_zero]
    exact ⟨⟨(Nat.cast_le.mpr hc.1).trans hb.1, hb.2.trans (Nat.cast_le.mpr hc.2)⟩,
      fun _ _ ha hb => False.elim ((not_le.mpr hb) ha)⟩
  | succ k ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [add_mul, one_mul] at hz
    have hn := within_next hh (step_count hw fun i hi => hz i (by omega)) hb
    have hg := good_of_bounds hb.1 hn.2 hc.1
    obtain ⟨h₁, h₂⟩ := ih (by omega) (fun i hi => by
      rw [Nat.testBit_shiftRight, hz _ (by omega), add_assoc]) hn hc.2
    rw [show h + (k + 1) * (16 * w) = h + 16 * w + k * (16 * w) by ring]
    refine ⟨h₁, fun v hv hlo hhi => ?_⟩
    rcases lt_or_ge v ((2 * (h + 16 * w) : ℕ) : ℝ) with hlt | hge
    · exact hg _ hv hlo hlt
    · exact h₂ _ hv hge hhi

/-- A stage at `n`: the bounds `within n l r` and the estimate `good a n c d`. -/
private def Stage (a c d n l r : ℕ) := within n l r ∧ good a n c d

/-- Bounds for `θ(n)` give a stage that starts at `n`. -/
private lemma start {n l r : ℕ} (c d : ℕ) (h : within n l r) : Stage n c d n l r :=
  ⟨h, fun _ _ ha hb => False.elim ((not_le.mpr hb) ha)⟩

/-- A stage at `n` grows by `k` steps of `32 * w` integers if the conditions `hc` hold. -/
private lemma grow (s w k : ℕ) {a c d n l r l' r' : ℕ} (h : Stage a c d n l r)
    (hc : (w < 65535 ∧ n % 2 = 0 ∧ 2 * s < n ∧ n + k * (32 * w) < (2 * s + 3) ^ 2) ∧
      test w c d l' r' k (composites (n / 2) (k * (16 * w)) s) (n / 2) l r = true) :
    Stage a c d (n + k * (32 * w)) l' r' := by
  obtain ⟨⟨hw, hn, hs, hb⟩, htest⟩ := hc
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
  rw [Nat.mul_div_cancel_left m (by decide)] at htest
  have he : 2 * m + k * (32 * w) = 2 * (m + k * (16 * w)) := by ring
  rw [he] at hb ⊢
  obtain ⟨hw', hg⟩ := test_sound hw (by omega)
    (fun i hi => composite_iff hi (by omega) hb) h.1 htest
  refine ⟨hw', fun v hv hlo hhi => ?_⟩
  rcases lt_or_ge v ((2 * m : ℕ) : ℝ) with hlt | hge
  · exact h.2 _ hv hlo hlt
  · exact hg _ hv hge hhi

private lemma seed : Stage 1024 0 0 1024 (970 * base) (1030 * base) := by
  apply start
  norm_num only [within, base, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith [theta_1024_bounds.1, theta_1024_bounds.2]

/-! ### The stages from $2^{10}$ to $2^{27}$

Generated data: the bounds `l`, `r` of each stage were computed outside Lean from those of the
stage before. For each step from $a$ to $b=a+32w$, the number of primes in $(a,b]$ times `lo a` is
added to `l`, and times `hi b` to `r`; at the end of the stage `l` is rounded down and `r` up to a
multiple of $10^7$. The first argument `s` of `grow` is the least one for which $(2s+3)^2$ exceeds
the end of the stage. `decide +kernel` checks every stage.
-/

-- Check the stages one after the other to bound the kernel's memory.
set_option Elab.async false

private lemma stage1 : Stage 1024 0 0 2048 40321590000000 41673510000000 :=
  grow 22 2 16 seed (by decide +kernel)

private lemma stage2 : Stage 1024 0 0 4096 82080900000000 83548150000000 :=
  grow 31 2 32 stage1 (by decide +kernel)

private lemma stage3 : Stage 1024 0 0 8192 164698930000000 166272770000000 :=
  grow 44 2 64 stage2 (by decide +kernel)

private lemma stage4 : Stage 1024 0 0 16384 332397820000000 334074810000000 :=
  grow 63 2 128 stage3 (by decide +kernel)

private lemma stage5 : Stage 1024 0 0 24576 499992240000000 501728580000000 :=
  grow 77 2 128 stage4 (by decide +kernel)

private lemma stage6 : Stage 1024 0 0 32768 665346900000000 667124880000000 :=
  grow 90 2 128 stage5 (by decide +kernel)

private lemma stage7 : Stage 1024 0 0 40960 832377980000000 834189100000000 :=
  grow 100 2 128 stage6 (by decide +kernel)

private lemma stage8 : Stage 1024 0 0 49152 999768650000000 1001607440000000 :=
  grow 110 2 128 stage7 (by decide +kernel)

private lemma stage9 : Stage 1024 0 0 57344 1169803180000000 1171666130000000 :=
  grow 119 2 128 stage8 (by decide +kernel)

private lemma stage10 : Stage 1024 0 0 65536 1334159390000000 1336043030000000 :=
  grow 127 2 128 stage9 (by decide +kernel)

private lemma stage11 : Stage 1024 0 0 98304 2004795850000000 2006887850000000 :=
  grow 156 8 128 stage10 (by decide +kernel)

private lemma stage12 : Stage 1024 0 0 131072 2675417240000000 2677658450000000 :=
  grow 180 8 128 stage11 (by decide +kernel)

private lemma stage13 : Stage 1024 0 0 163840 3344999970000000 3347358540000000 :=
  grow 201 8 128 stage12 (by decide +kernel)

private lemma stage14 : Stage 1024 0 0 196608 4015307780000000 4017764080000000 :=
  grow 221 8 128 stage13 (by decide +kernel)

private lemma stage15 : Stage 1024 0 0 229376 4687355350000000 4689896090000000 :=
  grow 238 8 128 stage14 (by decide +kernel)

private lemma stage16 : Stage 1024 0 0 262144 5353525310000000 5356140260000000 :=
  grow 255 8 128 stage15 (by decide +kernel)

private lemma stage17 : Stage 1024 0 0 294912 6022810760000000 6025492850000000 :=
  grow 271 8 128 stage16 (by decide +kernel)

private lemma stage18 : Stage 1024 0 0 327680 6700425240000000 6703169690000000 :=
  grow 285 8 128 stage17 (by decide +kernel)

private lemma stage19 : Stage 1024 0 0 360448 7370330930000000 7373132260000000 :=
  grow 299 8 128 stage18 (by decide +kernel)

private lemma stage20 : Stage 1024 0 0 393216 8039788580000000 8042643250000000 :=
  grow 313 8 128 stage19 (by decide +kernel)

private lemma stage21 : Stage 1024 0 0 425984 8705648620000000 8708553010000000 :=
  grow 325 8 128 stage20 (by decide +kernel)

private lemma stage22 : Stage 1024 0 0 458752 9375715360000000 9378667340000000 :=
  grow 338 8 128 stage21 (by decide +kernel)

private lemma stage23 : Stage 1024 0 0 491520 10048953800000000 10051951050000000 :=
  grow 350 8 128 stage22 (by decide +kernel)

private lemma stage24 : Stage 1024 0 0 524288 10723477740000000 10726518600000000 :=
  grow 361 8 128 stage23 (by decide +kernel)

private lemma stage25 : Stage 1024 0 0 557056 11390667130000000 11393749330000000 :=
  grow 372 8 128 stage24 (by decide +kernel)

private lemma stage26 : Stage 1024 0 0 589824 12064645030000000 12067767290000000 :=
  grow 383 8 128 stage25 (by decide +kernel)

private lemma stage27 : Stage 1024 0 0 622592 12736804930000000 12739965670000000 :=
  grow 394 8 128 stage26 (by decide +kernel)

private lemma stage28 : Stage 1024 0 0 655360 13400133810000000 13403331320000000 :=
  grow 404 8 128 stage27 (by decide +kernel)

private lemma stage29 : Stage 1024 0 0 688128 14071711600000000 14074945180000000 :=
  grow 414 8 128 stage28 (by decide +kernel)

private lemma stage30 : Stage 1024 0 0 720896 14740148170000000 14743416680000000 :=
  grow 424 8 128 stage29 (by decide +kernel)

private lemma stage31 : Stage 1024 0 0 753664 15407791530000000 15411094230000000 :=
  grow 433 8 128 stage30 (by decide +kernel)

private lemma stage32 : Stage 1024 0 0 786432 16084257050000000 16087593340000000 :=
  grow 442 8 128 stage31 (by decide +kernel)

private lemma stage33 : Stage 1024 0 0 819200 16753050770000000 16756419510000000 :=
  grow 452 8 128 stage32 (by decide +kernel)

private lemma stage34 : Stage 1024 0 0 851968 17427440890000000 17430841700000000 :=
  grow 461 8 128 stage33 (by decide +kernel)

private lemma stage35 : Stage 1024 0 0 884736 18101225660000000 18104657940000000 :=
  grow 469 8 128 stage34 (by decide +kernel)

private lemma stage36 : Stage 1024 0 0 917504 18768968890000000 18772431500000000 :=
  grow 478 8 128 stage35 (by decide +kernel)

private lemma stage37 : Stage 1024 0 0 950272 19439291960000000 19442784560000000 :=
  grow 486 8 128 stage36 (by decide +kernel)

private lemma stage38 : Stage 1024 0 0 983040 20102834080000000 20106355850000000 :=
  grow 495 8 128 stage37 (by decide +kernel)

private lemma stage39 : Stage 1024 0 0 1015808 20778457990000000 20782009030000000 :=
  grow 503 8 128 stage38 (by decide +kernel)

private lemma stage40 : Stage 1024 0 0 1048576 21447144180000000 21450723660000000 :=
  grow 511 8 128 stage39 (by decide +kernel)

private lemma stage41 : Stage 1048576 1000 1650 1114112 22793286480000000 22796944970000000 :=
  grow 527 16 128 (start 1000 1650 stage40.1) (by decide +kernel)

private lemma stage42 : Stage 1048576 1000 1650 1179648 24138840220000000 24142574680000000 :=
  grow 542 16 128 stage41 (by decide +kernel)

private lemma stage43 : Stage 1048576 1000 1650 1245184 25472224900000000 25476031640000000 :=
  grow 557 16 128 stage42 (by decide +kernel)

private lemma stage44 : Stage 1048576 1000 1650 1310720 26817826380000000 26821704590000000 :=
  grow 571 16 128 stage43 (by decide +kernel)

private lemma stage45 : Stage 1048576 1000 1650 1376256 28153199870000000 28157146350000000 :=
  grow 586 16 128 stage44 (by decide +kernel)

private lemma stage46 : Stage 1048576 1000 1650 1441792 29501200370000000 29505213740000000 :=
  grow 599 16 128 stage45 (by decide +kernel)

private lemma stage47 : Stage 1048576 1000 1650 1507328 30852088360000000 30856167360000000 :=
  grow 613 16 128 stage46 (by decide +kernel)

private lemma stage48 : Stage 1048576 1000 1650 1572864 32184935330000000 32189077390000000 :=
  grow 626 16 128 stage47 (by decide +kernel)

private lemma stage49 : Stage 1048576 1000 1650 1638400 33523147230000000 33527350970000000 :=
  grow 639 16 128 stage48 (by decide +kernel)

private lemma stage50 : Stage 1048576 1000 1650 1703936 34864809110000000 34869073510000000 :=
  grow 652 16 128 stage49 (by decide +kernel)

private lemma stage51 : Stage 1048576 1000 1650 1769472 36195944540000000 36200267970000000 :=
  grow 664 16 128 stage50 (by decide +kernel)

private lemma stage52 : Stage 1048576 1000 1650 1835008 37549102400000000 37553484300000000 :=
  grow 676 16 128 stage51 (by decide +kernel)

private lemma stage53 : Stage 1048576 1000 1650 1900544 38893787790000000 38898227170000000 :=
  grow 688 16 128 stage52 (by decide +kernel)

private lemma stage54 : Stage 1048576 1000 1650 1966080 40237824820000000 40242320390000000 :=
  grow 700 16 128 stage53 (by decide +kernel)

private lemma stage55 : Stage 1048576 1000 1650 2031616 41581701600000000 41586252300000000 :=
  grow 712 16 128 stage54 (by decide +kernel)

private lemma stage56 : Stage 1048576 1000 1650 2097152 42916642510000000 42921247330000000 :=
  grow 723 16 128 stage55 (by decide +kernel)

private lemma stage57 : Stage 2097152 1250 2500 2228224 45601288220000000 45606042830000000 :=
  grow 745 32 128 (start 1250 2500 stage56.1) (by decide +kernel)

private lemma stage58 : Stage 2097152 1250 2500 2359296 48275472130000000 48280370710000000 :=
  grow 767 32 128 stage57 (by decide +kernel)

private lemma stage59 : Stage 2097152 1250 2500 2490368 50956809360000000 50961846850000000 :=
  grow 788 32 128 stage58 (by decide +kernel)

private lemma stage60 : Stage 2097152 1250 2500 2621440 53642314760000000 53647487060000000 :=
  grow 809 32 128 stage59 (by decide +kernel)

private lemma stage61 : Stage 2097152 1250 2500 2752512 56328125010000000 56333428110000000 :=
  grow 829 32 128 stage60 (by decide +kernel)

private lemma stage62 : Stage 2097152 1250 2500 2883584 59018935520000000 59024366180000000 :=
  grow 848 32 128 stage61 (by decide +kernel)

private lemma stage63 : Stage 2097152 1250 2500 3014656 61701534300000000 61707089290000000 :=
  grow 867 32 128 stage62 (by decide +kernel)

private lemma stage64 : Stage 2097152 1250 2500 3145728 64376366340000000 64382041930000000 :=
  grow 886 32 128 stage63 (by decide +kernel)

private lemma stage65 : Stage 2097152 1250 2500 3276800 67082876030000000 67088670590000000 :=
  grow 904 32 128 stage64 (by decide +kernel)

private lemma stage66 : Stage 2097152 1250 2500 3407872 69759096610000000 69765006510000000 :=
  grow 922 32 128 stage65 (by decide +kernel)

private lemma stage67 : Stage 2097152 1250 2500 3538944 72417160480000000 72423182910000000 :=
  grow 940 32 128 stage66 (by decide +kernel)

private lemma stage68 : Stage 2097152 1250 2500 3670016 75104352690000000 75110486180000000 :=
  grow 957 32 128 stage67 (by decide +kernel)

private lemma stage69 : Stage 2097152 1250 2500 3801088 77793548900000000 77799791870000000 :=
  grow 974 32 128 stage68 (by decide +kernel)

private lemma stage70 : Stage 2097152 1250 2500 3932160 80490447350000000 80496798030000000 :=
  grow 990 32 128 stage69 (by decide +kernel)

private lemma stage71 : Stage 2097152 1250 2500 4063232 83170562140000000 83177017980000000 :=
  grow 1007 32 128 stage70 (by decide +kernel)

private lemma stage72 : Stage 2097152 1250 2500 4194304 85853863420000000 85860423220000000 :=
  grow 1023 32 128 stage71 (by decide +kernel)

private lemma stage73 : Stage 4194304 2000 3400 4718592 96585689380000000 96593133270000000 :=
  grow 1085 128 128 (start 2000 3400 stage72.1) (by decide +kernel)

private lemma stage74 : Stage 4194304 2000 3400 5242880 107328600420000000 107336854540000000 :=
  grow 1144 128 128 stage73 (by decide +kernel)

private lemma stage75 : Stage 4194304 2000 3400 5767168 118043726160000000 118052729090000000 :=
  grow 1200 128 128 stage74 (by decide +kernel)

private lemma stage76 : Stage 4194304 2000 3400 6291456 128785029150000000 128794735750000000 :=
  grow 1253 128 128 stage75 (by decide +kernel)

private lemma stage77 : Stage 4194304 2000 3400 6815744 139513996540000000 139524363100000000 :=
  grow 1304 128 128 stage76 (by decide +kernel)

private lemma stage78 : Stage 4194304 2000 3400 7340032 150268741720000000 150279735480000000 :=
  grow 1354 128 128 stage77 (by decide +kernel)

private lemma stage79 : Stage 4194304 2000 3400 7864320 161000620950000000 161012211010000000 :=
  grow 1401 128 128 stage78 (by decide +kernel)

private lemma stage80 : Stage 4194304 2000 3400 8388608 171724264750000000 171736424700000000 :=
  grow 1447 128 128 stage79 (by decide +kernel)

private lemma stage81 : Stage 8388608 2850 4800 9437184 193197095210000000 193210947500000000 :=
  grow 1535 256 128 (start 2850 4800 stage80.1) (by decide +kernel)

private lemma stage82 : Stage 8388608 2850 4800 10485760 214656810860000000 214672212380000000 :=
  grow 1618 256 128 stage81 (by decide +kernel)

private lemma stage83 : Stage 8388608 2850 4800 11534336 236135384890000000 236152221600000000 :=
  grow 1697 256 128 stage82 (by decide +kernel)

private lemma stage84 : Stage 8388608 2850 4800 12582912 257622100950000000 257640285840000000 :=
  grow 1773 256 128 stage83 (by decide +kernel)

private lemma stage85 : Stage 8388608 2850 4800 13631488 279066071690000000 279085519040000000 :=
  grow 1845 256 128 stage84 (by decide +kernel)

private lemma stage86 : Stage 8388608 2850 4800 14680064 300548805270000000 300569453200000000 :=
  grow 1915 256 128 stage85 (by decide +kernel)

private lemma stage87 : Stage 8388608 2850 4800 15728640 322014145100000000 322035935400000000 :=
  grow 1982 256 128 stage86 (by decide +kernel)

private lemma stage88 : Stage 8388608 2850 4800 16777216 343483159950000000 343506044450000000 :=
  grow 2047 256 128 stage87 (by decide +kernel)

private lemma stage89 : Stage 16777216 3950 6800 18874368 386460624930000000 386486757020000000 :=
  grow 2171 512 128 (start 3950 6800 stage88.1) (by decide +kernel)

private lemma stage90 : Stage 16777216 3950 6800 20971520 429368008280000000 429397109740000000 :=
  grow 2289 512 128 stage89 (by decide +kernel)

private lemma stage91 : Stage 16777216 3950 6800 23068672 472331129300000000 472362984850000000 :=
  grow 2400 512 128 stage90 (by decide +kernel)

private lemma stage92 : Stage 16777216 3950 6800 25165824 515269912370000000 515304352640000000 :=
  grow 2507 512 128 stage91 (by decide +kernel)

private lemma stage93 : Stage 16777216 3950 6800 27262976 558212075710000000 558248941630000000 :=
  grow 2610 512 128 stage92 (by decide +kernel)

private lemma stage94 : Stage 16777216 3950 6800 29360128 601163001850000000 601202170910000000 :=
  grow 2708 512 128 stage93 (by decide +kernel)

private lemma stage95 : Stage 16777216 3950 6800 31457280 644119970660000000 644161335720000000 :=
  grow 2803 512 128 stage94 (by decide +kernel)

private lemma stage96 : Stage 16777216 3950 6800 33554432 687089695800000000 687133162860000000 :=
  grow 2895 512 128 stage95 (by decide +kernel)

private lemma stage97 : Stage 33554432 5500 9400 37748736 772899532110000000 772949221730000000 :=
  grow 3071 1024 128 (start 5500 9400 stage96.1) (by decide +kernel)

private lemma stage98 : Stage 33554432 5500 9400 41943040 858821466030000000 858876865970000000 :=
  grow 3237 1024 128 stage97 (by decide +kernel)

private lemma stage99 : Stage 33554432 5500 9400 46137344 944752093990000000 944812786900000000 :=
  grow 3395 1024 128 stage98 (by decide +kernel)

private lemma stage100 : Stage 33554432 5500 9400 50331648
    1030622430850000000 1030688089930000000 :=
  grow 3546 1024 128 stage99 (by decide +kernel)

private lemma stage101 : Stage 33554432 5500 9400 54525952
    1116452376490000000 1116522695230000000 :=
  grow 3691 1024 128 stage100 (by decide +kernel)

private lemma stage102 : Stage 33554432 5500 9400 58720256
    1202385655470000000 1202460404900000000 :=
  grow 3830 1024 128 stage101 (by decide +kernel)

private lemma stage103 : Stage 33554432 5500 9400 62914560
    1288249172980000000 1288328141000000000 :=
  grow 3965 1024 128 stage102 (by decide +kernel)

private lemma stage104 : Stage 33554432 5500 9400 67108864
    1374177182800000000 1374260191660000000 :=
  grow 4095 1024 128 stage103 (by decide +kernel)

private lemma stage105 : Stage 67108864 8000 13000 69206016
    1417112836750000000 1417198923920000000 :=
  grow 4159 2048 32 (start 8000 13000 stage104.1) (by decide +kernel)

private lemma stage106 : Stage 67108864 8000 13000 71303168
    1460074066910000000 1460163203960000000 :=
  grow 4221 2048 32 stage105 (by decide +kernel)

private lemma stage107 : Stage 67108864 8000 13000 73400320
    1503060797220000000 1503152880700000000 :=
  grow 4283 2048 32 stage106 (by decide +kernel)

private lemma stage108 : Stage 67108864 8000 13000 75497472
    1546000810650000000 1546095806310000000 :=
  grow 4343 2048 32 stage107 (by decide +kernel)

private lemma stage109 : Stage 67108864 8000 13000 77594624
    1588924431350000000 1589022234770000000 :=
  grow 4403 2048 32 stage108 (by decide +kernel)

private lemma stage110 : Stage 67108864 8000 13000 79691776
    1631820427060000000 1631921006550000000 :=
  grow 4463 2048 32 stage109 (by decide +kernel)

private lemma stage111 : Stage 67108864 8000 13000 81788928
    1674817362810000000 1674920671320000000 :=
  grow 4521 2048 32 stage110 (by decide +kernel)

private lemma stage112 : Stage 67108864 8000 13000 83886080
    1717757640120000000 1717863620200000000 :=
  grow 4578 2048 32 stage111 (by decide +kernel)

private lemma stage113 : Stage 67108864 8000 13000 85983232
    1760665614880000000 1760774210730000000 :=
  grow 4635 2048 32 stage112 (by decide +kernel)

private lemma stage114 : Stage 67108864 8000 13000 88080384
    1803614459840000000 1803725621300000000 :=
  grow 4692 2048 32 stage113 (by decide +kernel)

private lemma stage115 : Stage 67108864 8000 13000 90177536
    1846523276170000000 1846636947500000000 :=
  grow 4747 2048 32 stage114 (by decide +kernel)

private lemma stage116 : Stage 67108864 8000 13000 92274688
    1889487351610000000 1889603508280000000 :=
  grow 4802 2048 32 stage115 (by decide +kernel)

private lemma stage117 : Stage 67108864 8000 13000 94371840
    1932400673670000000 1932519285370000000 :=
  grow 4856 2048 32 stage116 (by decide +kernel)

private lemma stage118 : Stage 67108864 8000 13000 96468992
    1975390812840000000 1975511831310000000 :=
  grow 4910 2048 32 stage117 (by decide +kernel)

private lemma stage119 : Stage 67108864 8000 13000 98566144
    2018384871680000000 2018508245130000000 :=
  grow 4963 2048 32 stage118 (by decide +kernel)

private lemma stage120 : Stage 67108864 8000 13000 100663296
    2061251316740000000 2061377035390000000 :=
  grow 5016 2048 32 stage119 (by decide +kernel)

private lemma stage121 : Stage 67108864 8000 13000 102760448
    2104275757260000000 2104403752780000000 :=
  grow 5068 2048 32 stage120 (by decide +kernel)

private lemma stage122 : Stage 67108864 8000 13000 104857600
    2147240074240000000 2147370340940000000 :=
  grow 5119 2048 32 stage121 (by decide +kernel)

private lemma stage123 : Stage 67108864 8000 13000 106954752
    2190134044960000000 2190266552410000000 :=
  grow 5170 2048 32 stage122 (by decide +kernel)

private lemma stage124 : Stage 67108864 8000 13000 109051904
    2233177297830000000 2233312002220000000 :=
  grow 5220 2048 32 stage123 (by decide +kernel)

private lemma stage125 : Stage 67108864 8000 13000 111149056
    2276125082020000000 2276261951320000000 :=
  grow 5270 2048 32 stage124 (by decide +kernel)

private lemma stage126 : Stage 67108864 8000 13000 113246208
    2319079061800000000 2319218093870000000 :=
  grow 5320 2048 32 stage125 (by decide +kernel)

private lemma stage127 : Stage 67108864 8000 13000 115343360
    2361923981810000000 2362065119300000000 :=
  grow 5369 2048 32 stage126 (by decide +kernel)

private lemma stage128 : Stage 67108864 8000 13000 117440512
    2404884193040000000 2405027416310000000 :=
  grow 5417 2048 32 stage127 (by decide +kernel)

private lemma stage129 : Stage 67108864 8000 13000 119537664
    2447773867610000000 2447919147340000000 :=
  grow 5466 2048 32 stage128 (by decide +kernel)

private lemma stage130 : Stage 67108864 8000 13000 121634816
    2490713135400000000 2490860471210000000 :=
  grow 5513 2048 32 stage129 (by decide +kernel)

private lemma stage131 : Stage 67108864 8000 13000 123731968
    2533661001880000000 2533810344380000000 :=
  grow 5561 2048 32 stage130 (by decide +kernel)

private lemma stage132 : Stage 67108864 8000 13000 125829120
    2576652908700000000 2576804257850000000 :=
  grow 5608 2048 32 stage131 (by decide +kernel)

private lemma stage133 : Stage 67108864 8000 13000 127926272
    2619594209210000000 2619747535840000000 :=
  grow 5654 2048 32 stage132 (by decide +kernel)

private lemma stage134 : Stage 67108864 8000 13000 130023424
    2662584728620000000 2662740009400000000 :=
  grow 5700 2048 32 stage133 (by decide +kernel)

private lemma stage135 : Stage 67108864 8000 13000 132120576
    2705521344370000000 2705678549930000000 :=
  grow 5746 2048 32 stage134 (by decide +kernel)

private lemma stage136 : Stage 67108864 8000 13000 134217728
    2748418901570000000 2748578029440000000 :=
  grow 5792 2048 32 stage135 (by decide +kernel)

/-! ### The bounds -/

private lemma of_stage {a b c d l r : ℕ} (hs : Stage a c d b l r) (k : ℕ)
    (hk : a = 2 ^ k ∧ b = 2 ^ (k + 1) ∧ 2 ^ 20 ≤ a) (hd : (d : ℝ) + 1 ≤ 0.0016 * a) {v : ℝ}
    (hv : 2 ^ k ≤ v) (hu : v < 2 ^ (k + 1))
    (h : (c : ℝ) ≤ psi v - theta v ∧ psi v - theta v ≤ d) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.0015 * v ∧ psi v - theta v ≤ 0.0016 * v - 1 := by
  have hav : (a : ℝ) ≤ v := by rw [hk.1]; exact_mod_cast hv
  have hvb : v < (b : ℝ) := by rw [hk.2.1]; exact_mod_cast hu
  have h20 : (2 : ℝ) ^ 20 ≤ a := by exact_mod_cast hk.2.2
  exact ⟨hs.2 v (h20.trans hav) hav hvb h.1 h.2, by linarith [h.2]⟩

private lemma bounds {v : ℝ} (hv : 2 ^ 20 ≤ v) (hu : v < 2 ^ 27) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.0015 * v ∧ psi v - theta v ≤ 0.0016 * v - 1 := by
  have ht := psi_sub_theta_dyadic_bounds
  rcases lt_or_ge v (2 ^ 21) with h | h21
  · exact of_stage stage56 20 (by norm_num) (by norm_num) hv h
      (by exact_mod_cast ht 20 1000 1650 (by simp) v hv h)
  rcases lt_or_ge v (2 ^ 22) with h | h22
  · exact of_stage stage72 21 (by norm_num) (by norm_num) h21 h
      (by exact_mod_cast ht 21 1250 2500 (by simp) v h21 h)
  rcases lt_or_ge v (2 ^ 23) with h | h23
  · exact of_stage stage80 22 (by norm_num) (by norm_num) h22 h
      (by exact_mod_cast ht 22 2000 3400 (by simp) v h22 h)
  rcases lt_or_ge v (2 ^ 24) with h | h24
  · exact of_stage stage88 23 (by norm_num) (by norm_num) h23 h
      (by exact_mod_cast ht 23 2850 4800 (by simp) v h23 h)
  rcases lt_or_ge v (2 ^ 25) with h | h25
  · exact of_stage stage96 24 (by norm_num) (by norm_num) h24 h
      (by exact_mod_cast ht 24 3950 6800 (by simp) v h24 h)
  rcases lt_or_ge v (2 ^ 26) with h | h26
  · exact of_stage stage104 25 (by norm_num) (by norm_num) h25 h
      (by exact_mod_cast ht 25 5500 9400 (by simp) v h25 h)
  · exact of_stage stage136 26 (by norm_num) (by norm_num) h26 hu
      (by exact_mod_cast ht 26 8000 13000 (by simp) v h26 hu)

/-- **Linear error bound for Chebyshev's psi function on a finite range.**
Let $\psi(v)=\sum_{n\le v}\Lambda(n)$, where $\Lambda$ is the von Mangoldt function. For every real
number $v$ with $2^{20}\le v<2^{27}$, $|\psi(v)-\lfloor v\rfloor|\le0.0015\,v$. -/
public theorem abs_psi_sub_floor_le_mul_self {v : ℝ} (hv : 2 ^ 20 ≤ v) (hu : v < 2 ^ 27) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.0015 * v :=
  (bounds hv hu).1

/-- **Linear bounds for Chebyshev's theta function on a finite range.**
Let $\theta(v)=\sum_{p\le v}\log p$, the sum running over primes. For every real number $v$ with
$2^{20}\le v<2^{27}$, $0.9969\,v\le\theta(v)\le1.0015\,v$. -/
public theorem theta_linear_bounds {v : ℝ} (hv : 2 ^ 20 ≤ v) (hu : v < 2 ^ 27) :
    0.9969 * v ≤ theta v ∧ theta v ≤ 1.0015 * v := by
  obtain ⟨h, hd⟩ := bounds hv hu
  have h₁ := Nat.floor_le ((by positivity : (0 : ℝ) ≤ 2 ^ 20).trans hv)
  have h₂ := Nat.lt_floor_add_one v
  have h₃ := Chebyshev.theta_le_psi v
  rw [abs_le] at h
  constructor <;> linarith

/-- **Bounds for Chebyshev's theta function at $2^{24}$.**
The sum $\theta(2^{24})$ of $\log p$ over the primes $p\le2^{24}=16777216$ satisfies
$16771638\le\theta(2^{24})\le16772757$. -/
public theorem theta_two_pow_24_bounds :
    16771638 ≤ theta (2 ^ 24) ∧ theta (2 ^ 24) ≤ 16772757 := by
  obtain ⟨hl, hr⟩ := stage88.1
  norm_num [base] at hl hr ⊢
  constructor <;> linarith

end MetaMathlibExt.ChebyshevFiniteRange
