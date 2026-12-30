/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import CSLibExt.ComputerScience.StochasticRounding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Int.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stagnation and lost updates under round to nearest at $p$ bits, and stochastic rounding

Why does a counter kept in bf16 stop at $256$, and which updates does a low-precision weight drop?
Rounding is round to nearest with ties to even at precision $p$, the rounding $\mathrm{fl}_p$ of the
floating-point model: it has no exponent range, so bf16 stands here for its $p = 8$ significand bits
only (fp16 for $p = 11$, fp32 for $p = 24$). For $p \ge 2$ the counter $c_0 = 0$,
$c_{n+1} = \mathrm{fl}_p(c_n + 1)$ equals $\min(n, 2^p)$ for every $n$. For every $p$ and integer
$k$, a float $x$ with $p$ significand bits in $[2^k, 2^{k+1})$ is left unchanged by the addition of
any $0 \le y < 2^{k - p}$. Stochastic rounding, which rounds $x$ up to the next multiple of its last
place with probability equal to its distance to the lower multiple divided by the last place, has
mean exactly $x$ for a uniform $u$ in $[0, 1]$, for every $p$ and every real $x$.

* `counter`, `sr`: the counter that adds one with rounding at precision $p$, and proportional
  stochastic rounding of $x$ between the two multiples of its last place at precision $p$, driven
  by a real $u$.
* `sr_eq`: for every $p$, $x$ and $u$, with $e$ the exponent of the last place and $t = x/2^e$,
  $\mathrm{sr}_p(x, u)$ is $(\lfloor t \rfloor + 1) 2^e$ when $u < t - \lfloor t \rfloor$ and
  $\lfloor t \rfloor 2^e$ otherwise.
* `counter_eq`: for $p \ge 2$, the counter equals $\min(n, 2^p)$ at every step $n$.
* `fl_add_eq_self`: for every $p$ and integer $k$, a float $x$ with $p$ significand bits and
  $2^k \le x < 2^{k+1}$, and $0 \le y < 2^{k-p}$, $\mathrm{fl}_p(x + y) = x$.
* `integral_sr`: for every $p$ and $x$, the integral of $\mathrm{sr}_p(x, u)$ over $u \in [0, 1]$ is
  $x$.

**Reading.** With round to nearest, ties to even, at $p \ge 2$ significand bits, a counter that adds
one stops at $2^p$: $256$ for bf16 and $2048$ for fp16. A float in $[2^k, 2^{k+1})$ ignores every
addition of $0 \le y < 2^{k-p}$, less than half of its last place $2^{k-p+1}$. Stochastic rounding
keeps the mean of each rounding exact, for every precision and every value.

## References

* IEEE Standard for Floating-Point Arithmetic, IEEE Std 754-2019.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002).
* S. Gupta, A. Agrawal, K. Gopalakrishnan and P. Narayanan, *Deep learning with limited numerical
  precision*, Proceedings of the 32nd International Conference on Machine Learning (ICML), PMLR 37
  (2015).
* P. Zamirai, J. Zhang, C. R. Aberger and C. De Sa, *Revisiting BFloat16 training*, arXiv:2010.06192
  (2020).
* M. P. Connolly, N. J. Higham and T. Mary, *Stochastic rounding and its probabilistic backward
  error analysis*, SIAM Journal on Scientific Computing 43 (2021).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LowPrecisionStagnation

open Cslib.Algorithms.Lean.FloatingPoint
open MeasureTheory Set
open Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding

/-- **The counter that adds one with round to nearest, ties to even, at precision $p$.** For a
precision $p$, the sequence $c_0 = 0$ and
$c_{n+1} = \mathrm{fl}_p(c_n + 1)$, where $\mathrm{fl}_p$ rounds to nearest, ties to even, with $p$
significand bits.

Source: introduced here as notation. -/
noncomputable def counter (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => fl p (counter p n + 1)

/-- **Proportional stochastic rounding between the two multiples of the last place, at precision
$p$.** For a precision $p$ and real numbers $x$ and $u$, let $e$ be the exponent of the last place
of $x$ at precision $p$ (for $x = 0$ it is $1 - p$, since the integer logarithm of $0$ is $0$),
$t = x / 2^e$, $\ell = \lfloor t \rfloor 2^e$ and $h = (\lfloor t \rfloor + 1) 2^e$. Then
$\mathrm{sr}_p(x, u) = h$ when $u$ is less than the proportional probability
$(x - \ell)/(h - \ell)$, clipped to $[0, 1]$, and $\mathrm{sr}_p(x, u) = \ell$ otherwise. It is
defined for every real $u$; the statements use $u$ in $[0, 1]$.

Source: proportional stochastic rounding is that of M. P. Connolly, N. J. Higham and T. Mary,
*Stochastic rounding and its probabilistic backward error analysis*, SIAM Journal on Scientific
Computing 43 (2021), and is used for training by S. Gupta, A. Agrawal, K. Gopalakrishnan and P.
Narayanan, *Deep learning with limited numerical precision*, Proceedings of the 32nd International
Conference on Machine Learning (ICML), PMLR 37 (2015); written here as notation, between the two
multiples of the last place. -/
noncomputable def sr (p : ℕ) (x u : ℝ) : ℝ :=
  StochasticRounding.round x (⌊x / 2 ^ ulpExp p x⌋ * 2 ^ ulpExp p x)
    ((⌊x / 2 ^ ulpExp p x⌋ + 1) * 2 ^ ulpExp p x) u

-- The proportional probability of `sr` is the fractional part of `x / 2^e`.
private lemma sr_prob (p : ℕ) (x : ℝ) :
    (probabilityUp x (⌊x / 2 ^ ulpExp p x⌋ * 2 ^ ulpExp p x)
      ((⌊x / 2 ^ ulpExp p x⌋ + 1) * 2 ^ ulpExp p x) : ℝ) =
      x / 2 ^ ulpExp p x - ⌊x / 2 ^ ulpExp p x⌋ := by
  set e := ulpExp p x
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hfrac : (x - ⌊x / 2 ^ e⌋ * 2 ^ e) / ((⌊x / 2 ^ e⌋ + 1) * 2 ^ e - ⌊x / 2 ^ e⌋ * 2 ^ e) =
      x / 2 ^ e - ⌊x / 2 ^ e⌋ := by
    field_simp
    ring
  have h0 : 0 ≤ x / 2 ^ e - ⌊x / 2 ^ e⌋ := sub_nonneg.2 (Int.floor_le _)
  have h1 : x / 2 ^ e - ⌊x / 2 ^ e⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (x / 2 ^ e)]
  simp only [probabilityUp, hfrac, min_eq_right h1, max_eq_right h0]

/-- **For every precision $p$ and real numbers $x$ and $u$, stochastic rounding is the multiple
$(\lfloor t \rfloor + 1) 2^e$ when $u < t - \lfloor t \rfloor$ and $\lfloor t \rfloor 2^e$
otherwise, with $e$ the exponent of the last place of $x$ and $t = x / 2^e$.** Let $p$ be a
natural number and $x$, $u$ real numbers, $e$ the exponent of the last place of $x$ at precision $p$
and $t = x / 2^e$. Then $\mathrm{sr}_p(x, u) = (\lfloor t \rfloor + 1) 2^e$ if
$u < t - \lfloor t \rfloor$ and $\mathrm{sr}_p(x, u) = \lfloor t \rfloor 2^e$ otherwise.

Source: derived here, with its proof, from the definition. -/
theorem sr_eq (p : ℕ) (x u : ℝ) :
    sr p x u = (⌊x / 2 ^ ulpExp p x⌋ +
      if u < x / 2 ^ ulpExp p x - ⌊x / 2 ^ ulpExp p x⌋ then 1 else 0) * 2 ^ ulpExp p x := by
  unfold sr StochasticRounding.round
  rw [sr_prob]
  split_ifs <;> ring

section Proofs

-- the exponent of the last place on the binade `[2^k, 2^(k + 1))`
private lemma ulpExp_eq {p : ℕ} {x : ℝ} {k : ℤ} (h₁ : (2 : ℝ) ^ k ≤ |x|) (h₂ : |x| < 2 ^ (k + 1)) :
    ulpExp p x = k - ((p : ℤ) - 1) := by
  have hx : 0 < |x| := lt_of_lt_of_le (by positivity) h₁
  have hlo : k ≤ Int.log 2 |x| := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).1
    (by exact_mod_cast h₁)
  have hhi : Int.log 2 |x| < k + 1 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx).1
    (by exact_mod_cast h₂)
  unfold ulpExp
  omega

-- rounding an integer plus less than one half gives the integer
private lemma rne_int_add {M : ℤ} {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 1 / 2) :
    rne ((M : ℝ) + d) = M := by
  have hf : ⌊(M : ℝ) + d⌋ = M := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨h0, by linarith⟩, add_zero]
  unfold rne
  rw [hf]
  have : (M : ℝ) + d - M < 1 / 2 := by linarith
  simp only [this, ↓reduceIte]

-- every natural number up to `2^p` is a float with `p` bits
private lemma isFloat_natCast {p : ℕ} (hp : 1 ≤ p) {n : ℕ} (hn : n ≤ 2 ^ p) :
    IsFloat p (n : ℝ) := by
  rcases lt_or_eq_of_le hn with hlt | heq
  · refine ⟨n, 0, ?_, by simp⟩
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hlt
  · refine ⟨2 ^ (p - 1), 1, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    · rw [heq]
      push_cast
      rw [zpow_one, ← pow_succ, Nat.sub_add_cancel hp]

-- the tie at `2^p + 1` goes to the even neighbor `2^p` when `p ≥ 2`
private lemma fl_two_pow_add_one {p : ℕ} (hp : 2 ≤ p) : fl p ((2 : ℝ) ^ p + 1) = 2 ^ p := by
  have hulp : ulpExp p ((2 : ℝ) ^ p + 1) = 1 := by
    rw [ulpExp_eq (k := p)]
    · ring
    · rw [abs_of_pos (by positivity), zpow_natCast]; linarith
    · rw [abs_of_pos (by positivity), zpow_add_one₀ two_ne_zero, zpow_natCast]
      have : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
      linarith
  have hN : ((2 : ℝ) ^ p + 1) / 2 ^ (1 : ℤ) = ((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2 := by
    push_cast
    rw [zpow_one]
    have : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this]
    ring
  have hfloor : ⌊((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2⌋ = 2 ^ (p - 1) := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩, add_zero]
  have heven : Even ((2 : ℤ) ^ (p - 1)) := (even_two.pow_of_ne_zero (by omega))
  unfold fl
  rw [hulp, hN]
  unfold rne
  rw [hfloor]
  have h1 : ¬ (((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2 - ((2 ^ (p - 1) : ℤ) : ℝ) < 1 / 2) := by
    norm_num
  have h2 : ¬ (1 / 2 < ((2 ^ (p - 1) : ℤ) : ℝ) + 1 / 2 - ((2 ^ (p - 1) : ℤ) : ℝ)) := by
    norm_num
  simp only [h1, h2, heven, ↓reduceIte]
  push_cast
  rw [zpow_one, ← pow_succ, Nat.sub_add_cancel (by omega)]

end Proofs

/-- **For $p \ge 2$ significand bits, the counter that adds one with round to nearest, ties to even,
equals $\min(n, 2^p)$ at every step $n$.** Let $p \ge 2$. Then for every natural number $n$,
$c_n = \min(n, 2^p)$, where $c_0 = 0$ and $c_{n+1} = \mathrm{fl}_p(c_n + 1)$.

Source: ties to even are those of IEEE Standard for Floating-Point Arithmetic, IEEE Std 754-2019;
stagnation of recursive summation is discussed by N. J. Higham, *Accuracy and Stability of Numerical
Algorithms*, 2nd ed., SIAM (2002). Derived here: this statement for the counter and its proof. -/
theorem counter_eq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : counter p n = min (n : ℝ) (2 ^ p) := by
  induction n with
  | zero => simp [counter]
  | succ n ih =>
    rw [counter, ih]
    by_cases hn : n < 2 ^ p
    · have hle : ((n : ℝ)) ≤ 2 ^ p := by exact_mod_cast hn.le
      rw [min_eq_left hle]
      have hn1 : n + 1 ≤ 2 ^ p := hn
      have hfl := fl_eq_self (by omega) (isFloat_natCast (p := p) (by omega) hn1)
      push_cast at hfl
      rw [hfl, min_eq_left (by exact_mod_cast hn1)]
      push_cast
      ring
    · have hge : (2 : ℝ) ^ p ≤ n := by exact_mod_cast not_lt.1 hn
      rw [min_eq_right hge, fl_two_pow_add_one hp, min_eq_right (by push_cast; linarith)]

/-- **For a float $x > 0$ with $p$ significand bits in $[2^k, 2^{k+1})$ and $0 \le y < 2^{k-p}$,
round to nearest, ties to even, gives $\mathrm{fl}_p(x + y) = x$.** Let $p$ be a natural number, $k$
an integer, $x$ a float with $p$ significand bits such that $2^k \le x < 2^{k+1}$, and $y$ a real
number with $0 \le y < 2^{k-p}$. Then $\mathrm{fl}_p(x + y) = x$.

Source: lost weight updates in bf16 training are discussed by P. Zamirai, J. Zhang, C. R. Aberger
and C. De Sa, *Revisiting BFloat16 training*, arXiv:2010.06192 (2020). Derived here: this statement
and its proof. -/
theorem fl_add_eq_self {p : ℕ} {x y : ℝ} {k : ℤ} (hx : IsFloat p x)
    (hxk : 2 ^ k ≤ x) (hxk' : x < 2 ^ (k + 1)) (hy0 : 0 ≤ y) (hy : y < 2 ^ (k - p)) :
    fl p (x + y) = x := by
  set e : ℤ := k - ((p : ℤ) - 1) with he
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxk
  -- `x` is an integer multiple `M 2^e` of the last place, with `M < 2^p`
  obtain ⟨m, e', hm, rfl⟩ := hx
  have hm0 : 0 < m := by
    by_contra hc
    have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
    have : (m : ℝ) * 2 ^ e' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith
  have hmp : (m : ℝ) < 2 ^ p := by
    have : |m| < 2 ^ p := hm
    rw [abs_of_pos hm0] at this
    exact_mod_cast this
  have hee' : e ≤ e' := by
    by_contra hc
    have hc' : e' ≤ k - p := by omega
    have : (m : ℝ) * 2 ^ e' < 2 ^ k := by
      calc (m : ℝ) * 2 ^ e' < 2 ^ (p : ℤ) * 2 ^ e' := by
            rw [zpow_natCast]; exact mul_lt_mul_of_pos_right hmp (by positivity)
        _ ≤ 2 ^ (p : ℤ) * 2 ^ (k - p) := by
            gcongr; norm_num
        _ = 2 ^ k := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    linarith
  set M : ℤ := m * 2 ^ (e' - e).toNat with hM
  have hxM : (m : ℝ) * 2 ^ e' = M * 2 ^ e := by
    rw [hM]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring
  have hMp : (M : ℝ) < 2 ^ p := by
    have h : (M : ℝ) * 2 ^ e < 2 ^ (p : ℤ) * 2 ^ e := by
      rw [← hxM, ← zpow_add₀ two_ne_zero, show (p : ℤ) + e = k + 1 by omega]
      exact hxk'
    rw [zpow_natCast] at h
    exact lt_of_mul_lt_mul_right h h2e.le
  have hMp' : (M : ℝ) + 1 ≤ 2 ^ p := by
    have : M + 1 ≤ 2 ^ p := by
      have : M < 2 ^ p := by exact_mod_cast hMp
      omega
    exact_mod_cast this
  -- `y` is less than half the last place
  have hyhalf : y / 2 ^ e < 1 / 2 := by
    rw [div_lt_iff₀ h2e]
    have : (2 : ℝ) ^ (k - p) = 1 / 2 * 2 ^ e := by
      rw [he, show k - ((p : ℤ) - 1) = (k - p) + 1 by ring, zpow_add_one₀ two_ne_zero]
      ring
    linarith
  -- the sum stays in the binade of `x`
  have hsum : M * 2 ^ e + y < 2 ^ (k + 1) := by
    have h1 : (2 : ℝ) ^ (k + 1) = 2 ^ (p : ℤ) * 2 ^ e := by
      rw [← zpow_add₀ two_ne_zero]; congr 1; omega
    have h2 : y < 2 ^ e := by
      have : y / 2 ^ e < 1 := by linarith
      rwa [div_lt_one h2e] at this
    rw [h1, zpow_natCast]
    nlinarith
  have hulp : ulpExp p ((M : ℝ) * 2 ^ e + y) = e := by
    rw [hxM] at hxk
    refine ulpExp_eq (k := k) ?_ ?_
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hsum
  rw [hxM]
  unfold fl
  rw [hulp, add_div, mul_div_cancel_right₀ _ h2e.ne', rne_int_add (div_nonneg hy0 h2e.le) hyhalf]

/-- **For every precision $p$ and every real number $x$, stochastic rounding has mean $x$ for a
uniform $u$ in $[0, 1]$.** Let $p$ be a natural number and $x$ a real number. Then
$\int_0^1 \mathrm{sr}_p(x, u)\,du = x$.

Source: the exactness in mean of proportional stochastic rounding is in M. P. Connolly, N. J. Higham
and T. Mary, *Stochastic rounding and its probabilistic backward error analysis*, SIAM Journal on
Scientific Computing 43 (2021), and is the property used by S. Gupta, A. Agrawal, K. Gopalakrishnan
and P. Narayanan, *Deep learning with limited numerical precision*, Proceedings of the 32nd
International Conference on Machine Learning (ICML), PMLR 37 (2015). Derived here: this statement,
for the two multiples of the last place. -/
theorem integral_sr (p : ℕ) (x : ℝ) : ∫ u in (0 : ℝ)..1, sr p x u = x := by
  set e := ulpExp p x
  set l : ℝ := ⌊x / 2 ^ e⌋ * 2 ^ e with hl
  set h : ℝ := (⌊x / 2 ^ e⌋ + 1) * 2 ^ e with hh
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hlx : l ≤ x := by
    have := Int.floor_le (x / 2 ^ e)
    rw [hl]
    calc (⌊x / 2 ^ e⌋ : ℝ) * 2 ^ e ≤ x / 2 ^ e * 2 ^ e := by gcongr
      _ = x := div_mul_cancel₀ x h2e.ne'
  have hxh : x < h := by
    have := Int.lt_floor_add_one (x / 2 ^ e)
    rw [hh]
    calc x = x / 2 ^ e * 2 ^ e := (div_mul_cancel₀ x h2e.ne').symm
      _ < _ := by gcongr
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rcases hlx.eq_or_lt with hlx' | hlx'
  · -- `x` is a multiple of its last place: the proportional probability is `0`
    have hprob : (probabilityUp x l h : ℝ) = 0 := by
      have h1 := sr_prob p x
      change (probabilityUp x l h : ℝ) = x / 2 ^ e - ⌊x / 2 ^ e⌋ at h1
      have h2 : x / 2 ^ e = ⌊x / 2 ^ e⌋ := by
        rw [div_eq_iff h2e.ne', ← hl]
        exact hlx'.symm
      rw [h1, h2, Int.floor_intCast, sub_self]
    have hcongr : ∀ u ∈ Icc (0 : ℝ) 1, sr p x u = x := fun u hu => by
      change StochasticRounding.round x l h u = x
      simp only [StochasticRounding.round, hprob, not_lt.2 hu.1, ite_false]
      exact hlx'
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  · -- otherwise the two multiples are the neighbors of `x` among themselves
    have hpair : IsRoundingPair {l, h} x l h := by
      refine ⟨⟨⟨Or.inl rfl, hlx⟩, ?_⟩, ⟨⟨Or.inr rfl, hxh.le⟩, ?_⟩⟩
      · rintro y ⟨hy | hy, hyx⟩
        · exact hy.le
        · rw [hy] at hyx
          exact absurd hyx (not_le.2 hxh)
      · rintro y ⟨hy | hy, hxy⟩
        · rw [hy] at hxy
          exact absurd hxy (not_le.2 hlx')
        · exact hy.ge
    obtain ⟨-, -, hmap, -, -, -, hmean⟩ := stochastic_rounding_specification.1 {l, h} x l h hpair
    have hmeas : Measurable (StochasticRounding.round x l h) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have := hmean
    rw [← hmap, integral_map (f := fun r : ℝ => r) hmeas.aemeasurable
      aestronglyMeasurable_id] at this
    exact this

end Cslib.Algorithms.Lean.LowPrecisionStagnation
