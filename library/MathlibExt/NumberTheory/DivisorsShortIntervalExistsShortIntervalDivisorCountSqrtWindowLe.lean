/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.DivisorsShortInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.DivisorsShortIntervalCardUnsolvableSqAddPrimePow
import MathlibExt.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve

/-! # Divisors near `√(a n / b)`

The bound is Letendre's Proposition 5, whose proof the paper sketches in Section 6. The argument
here completes that sketch, sieving with the primes that do not divide `4 a b n` in place of the
paper's prime powers `p ^ (v_p(4 a b n) + 1)`.

Write `x₀ = √(a n / b)` and `f(d) = a (n / d) + b d` for a divisor `d` of `n`. Then
`f(d) - 2 b x₀ = b (d - x₀) ^ 2 / d`, so on the window `x₀ ≤ d ≤ x₀ + √(i x₀ / b)` the integers
`f(d)` lie in an interval of length `i`, and `f` is injective there. This gives the bound
`i + 1`. Moreover `f(d) ^ 2 - 4 a b n` is the square of `a (n / d) - b d`, so for every prime
`p ≥ 3` not dividing `4 a b n` the values `f(d)` avoid the residues `x` modulo `p` for which
`x ^ 2 - 4 a b n` is not a square; by `card_unsolvable_sq_add_primePow` there are at least
`(p - 1) / 2` of them. The large sieve `card_le_of_avoids_residues_primePow` with the primes up
to `Q = ⌈16 w log w⌉`, where `w = ω(4 a b n)`, of which at least `2 w` exist by Chebyshev's
bound `π(n) ≥ n log 2 / log n` for `n ≥ 4` (`Chebyshev.pi_ge_of_four_le`), then gives the bound
`4 i / w + 2048 w (log w) ^ 2` for `w ≥ 3`. The constant `2048` is derived here; the paper states
the bound with an unspecified constant depending on `a` and `b`.

## References

* [Patrick Letendre, *Divisors of an Integer in a Short Interval*
  (Proposition 5, p. 14, and Section 6, pp. 13–14)][letendre2026divisors]
-/

namespace MetaMathlibExt

namespace ShortIntervalDivisorCountSqrtWindow

open Real

-- The integer `a (n / d) + b d` attached to a divisor `d` of `n`.
private def value (a b n d : ℕ) : ℤ := a * (n / d : ℕ) + b * d

private theorem value_cast {a b n d : ℕ} (hd : d ∣ n) (hd0 : d ≠ 0) :
    ((value a b n d : ℤ) : ℝ) = a * n / d + b * d := by
  have hcast : ((n / d : ℕ) : ℝ) = n / d := Nat.cast_div hd (by exact_mod_cast hd0)
  simp only [value, Int.cast_add, Int.cast_mul, Int.cast_natCast, hcast]
  ring

-- `f(d) ^ 2 - 4 a b n = (a (n / d) - b d) ^ 2`.
private theorem value_sq_sub {a b n d : ℕ} (hd : d ∣ n) :
    value a b n d ^ 2 - 4 * a * b * n = ((a : ℤ) * (n / d : ℕ) - b * d) ^ 2 := by
  have hmul : ((n / d : ℕ) : ℤ) * d = n := by exact_mod_cast Nat.div_mul_cancel hd
  simp only [value]
  linear_combination (4 * (a : ℤ) * b) * hmul

-- On the window, `a n / d + b d` lies in `[2 b x₀, 2 b x₀ + i]`.
private theorem value_mem_Icc {A b x₀ h i d : ℝ} (hb : 0 < b) (hx₀ : 0 < x₀) (hi : 0 ≤ i)
    (hA : A = b * x₀ ^ 2) (hh : b * h ^ 2 = i * x₀) (hd₁ : x₀ ≤ d) (hd₂ : d ≤ x₀ + h) :
    2 * b * x₀ ≤ A / d + b * d ∧ A / d + b * d ≤ 2 * b * x₀ + i := by
  have hd : 0 < d := hx₀.trans_le hd₁
  have hkey : A / d + b * d - 2 * b * x₀ = b * (d - x₀) ^ 2 / d := by
    rw [hA]
    field_simp
    ring
  have hnonneg : 0 ≤ b * (d - x₀) ^ 2 / d := by positivity
  refine ⟨by linarith, ?_⟩
  have h0 : 0 ≤ d - x₀ := by linarith
  have hle : (d - x₀) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have hbound : b * (d - x₀) ^ 2 / d ≤ i := by
    rw [div_le_iff₀ hd]
    calc b * (d - x₀) ^ 2 ≤ b * h ^ 2 := by gcongr
      _ = i * x₀ := hh
      _ ≤ i * d := by gcongr
  linarith

-- `t ↦ x₀ ^ 2 / t + t` is injective on `[x₀, ∞)`.
private theorem eq_of_sq_div_add_eq {x₀ d d' : ℝ} (hx₀ : 0 < x₀) (hd : x₀ ≤ d) (hd' : x₀ ≤ d')
    (h : x₀ ^ 2 / d + d = x₀ ^ 2 / d' + d') : d = d' := by
  have hdpos : 0 < d := hx₀.trans_le hd
  have hd'pos : 0 < d' := hx₀.trans_le hd'
  have hprod : (d - d') * (d * d' - x₀ ^ 2) = d * d' * ((x₀ ^ 2 / d + d) - (x₀ ^ 2 / d' + d')) := by
    field_simp
    ring
  rw [h, sub_self, mul_zero] at hprod
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · have hsum : d + d' ≤ 2 * x₀ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]
    linarith

-- Chebyshev's bound gives at least `2 w` primes up to `Q = ⌈16 w log w⌉`, and `Q ≤ 32 w log w`.
private theorem exists_two_mul_le_primeCounting (w : ℕ) (hw : 3 ≤ w) :
    ∃ Q : ℕ, 1 ≤ Q ∧ 2 * w ≤ Nat.primeCounting Q ∧ (Q : ℝ) ≤ 32 * w * Real.log w := by
  have hwR : (3 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  have hL : 1 < Real.log w := by
    rw [Real.lt_log_iff_exp_lt hw0]
    linarith [Real.exp_one_lt_d9]
  set L := Real.log w with hLdef
  set T : ℝ := 16 * w * L with hTdef
  have hT : 48 ≤ T := by
    have : (48 : ℝ) = 16 * 3 * 1 := by norm_num
    rw [this, hTdef]
    gcongr
  set Q := ⌈T⌉₊ with hQdef
  have hQT : T ≤ Q := Nat.le_ceil T
  have hQT' : (Q : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have hQ2T : (Q : ℝ) ≤ 2 * T := by linarith
  have hQ7 : 7 ≤ Q := by
    have : (7 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  refine ⟨Q, by omega, ?_, by linarith⟩
  -- Chebyshev: `Q log 2 / log Q ≤ π Q`.
  have hpi4 := Chebyshev.pi_ge_of_four_le (n := Q) (by omega)
  have hlog2 := Real.log_two_gt_d9
  have hQpos : (1 : ℝ) < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos hQpos
  -- `log Q ≤ log (2 T) = 5 log 2 + log w + log L ≤ 5 log 2 + 2 L - 1`.
  have hlog2T : Real.log Q ≤ 5 * Real.log 2 + 2 * L - 1 := by
    have h1 : Real.log Q ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hQ2T
    have h2 : Real.log (2 * T) = Real.log 32 + Real.log w + Real.log L := by
      rw [hTdef, show (2 : ℝ) * (16 * w * L) = 32 * w * L by ring,
        Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hw0.ne']
    have h3 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      norm_num
    have h4 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [h2, h3] at h1
    linarith
  -- `2 w log Q ≤ Q log 2`.
  have hcmp : 2 * w * Real.log Q ≤ Q * Real.log 2 := by
    have hstep : 2 * w * (5 * Real.log 2 + 2 * L - 1) ≤ T * Real.log 2 := by
      rw [hTdef]
      nlinarith [mul_pos hw0 (show (0 : ℝ) < L - 1 by linarith)]
    calc 2 * w * Real.log Q ≤ 2 * w * (5 * Real.log 2 + 2 * L - 1) := by gcongr
      _ ≤ T * Real.log 2 := hstep
      _ ≤ Q * Real.log 2 := by gcongr
  have hpi : (2 * w : ℝ) ≤ Nat.primeCounting Q := by
    refine le_trans ?_ hpi4
    rw [le_div_iff₀ hlogQ]
    linarith
  exact_mod_cast hpi

-- The large sieve with the primes `3 ≤ p ≤ Q` not dividing `4 a b n`, for which the values
-- avoid the residues `x` with `x ^ 2 - 4 a b n` not a square.
private theorem card_le_of_sieve (a b n i Q : ℕ) (M : Finset ℤ) (c : ℤ)
    (hM : ∀ m ∈ M, c ≤ m ∧ m < c + (i + 1 : ℕ))
    (hsq : ∀ m ∈ M, ∃ y : ℤ, m ^ 2 - 4 * a * b * n = y ^ 2) (hQ : 1 ≤ Q)
    (hSpos : 0 < ((Finset.range (Q + 1)).filter fun p => p.Prime ∧ ¬ p ∣ 4 * a * b * n).card) :
    (M.card : ℝ) ≤ 2 * ((i + 1 : ℕ) + (Q : ℝ) ^ 2) /
      ((Finset.range (Q + 1)).filter fun p => p.Prime ∧ ¬ p ∣ 4 * a * b * n).card := by
  classical
  set S := (Finset.range (Q + 1)).filter fun p => p.Prime ∧ ¬ p ∣ 4 * a * b * n with hSdef
  set u : ℤ := -((4 * a * b * n : ℕ) : ℤ) with hudef
  let Ω : ℕ → Finset ℤ := fun p =>
    ((Finset.range p).filter fun x : ℕ => ¬ ∃ y : ℤ, (x : ℤ) ^ 2 + u ≡ y ^ 2 [ZMOD (p : ℤ)]).image
      (fun x : ℕ => (x : ℤ))
  have hΩcard_eq (p : ℕ) : (Ω p).card =
      ((Finset.range p).filter fun x : ℕ => ¬ ∃ y : ℤ, (x : ℤ) ^ 2 + u ≡ y ^ 2
        [ZMOD (p : ℤ)]).card :=
    Finset.card_image_of_injective _ Nat.cast_injective
  -- For `p ∈ S`, `2 |Ω p| = p ± 1`.
  have hcount (p : ℕ) (hp : p ∈ S) :
      2 * ((Ω p).card : ℤ) = p - 1 ∨ 2 * ((Ω p).card : ℤ) = p + 1 := by
    obtain ⟨-, hprime, hndvd⟩ := by simpa [hSdef] using hp
    have := Fact.mk hprime
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hndvd (by
        refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _) _
        norm_num)
    have hp3 : 3 ≤ p := by
      have := hprime.two_le
      omega
    have hu : ¬ (p : ℤ) ∣ u := by
      rw [hudef, Int.dvd_neg, Int.natCast_dvd_natCast]
      exact hndvd
    have h4 := (card_unsolvable_sq_add_primePow hp3 u hu).1
    simp only [zero_add, pow_one, pow_zero, one_mul] at h4
    rw [hΩcard_eq, h4]
    have hne : ((-u : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_neg]
      exact hu
    rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> rw [h] <;> omega
  have hΩlt (p : ℕ) (hp : p ∈ S) : (Ω p).card < p := by
    have hp3 : 3 ≤ p := by
      obtain ⟨-, hprime, hndvd⟩ := by simpa [hSdef] using hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hndvd (by
          refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _) _
          norm_num)
      have := hprime.two_le
      omega
    rcases hcount p hp with h | h <;> omega
  have hΩge (p : ℕ) (hp : p ∈ S) : p ≤ 3 * (Ω p).card := by
    have hp3 : 3 ≤ p := by
      obtain ⟨-, hprime, hndvd⟩ := by simpa [hSdef] using hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact hndvd (by
          refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _) _
          norm_num)
      have := hprime.two_le
      omega
    rcases hcount p hp with h | h <;> omega
  have hsieve := card_le_of_avoids_residues_primePow M (i + 1) (by omega) c hM S
    (fun p hp => by
      obtain ⟨-, hprime, -⟩ := by simpa [hSdef] using hp
      exact hprime)
    (fun _ => 1) (fun _ _ => le_rfl) Ω
    (fun p _ x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
      constructor
      · positivity
      · simpa using this)
    (fun p hp => by simpa using hΩlt p hp)
    (fun p hp m hm hmem => by
      obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hmem
      have hnot := (Finset.mem_filter.mp hx).2
      apply hnot
      obtain ⟨y, hy⟩ := hsq m hm
      refine ⟨y, ?_⟩
      have hmod : (x : ℤ) ≡ m [ZMOD (p : ℤ)] := by
        rw [hxm, pow_one]
        exact Int.mod_modEq m p
      have hsq' : (x : ℤ) ^ 2 + u ≡ m ^ 2 + u [ZMOD (p : ℤ)] := (hmod.pow 2).add_right u
      rw [hudef] at hsq' ⊢
      push_cast at hsq' ⊢
      rw [show m ^ 2 + -(4 * (a : ℤ) * b * n) = y ^ 2 by linarith] at hsq'
      exact hsq')
    (Q : ℝ) (by exact_mod_cast hQ)
  rw [Nat.floor_natCast] at hsieve
  -- The sum in the sieve is at least `|S| / 2`.
  set g : ℕ → ℝ := fun q => ∏ p ∈ q.primeFactors,
    (if p ∈ S ∧ q.factorization p = (fun _ => 1) p then
      ((Ω p).card : ℝ) / ((p : ℝ) ^ (fun _ => 1) p - (Ω p).card) else 0) with hgdef
  have hg_nonneg (q : ℕ) : 0 ≤ g q := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with hcond
    · have hlt : ((Ω p).card : ℝ) < p := by exact_mod_cast hΩlt p hcond.1
      apply div_nonneg (by positivity)
      simp only [pow_one]
      linarith
    · exact le_rfl
  have hg_prime (p : ℕ) (hp : p ∈ S) : 1 / 2 ≤ g p := by
    obtain ⟨-, hprime, -⟩ := by simpa [hSdef] using hp
    simp only [hgdef, hprime.primeFactors, Finset.prod_singleton, hprime.factorization_self,
      pow_one, and_true, hp, ↓reduceIte]
    have hlt : ((Ω p).card : ℝ) < p := by exact_mod_cast hΩlt p hp
    have hge : (p : ℝ) ≤ 3 * (Ω p).card := by exact_mod_cast hΩge p hp
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hSsub : S ⊆ Finset.Icc 1 Q := by
    intro p hp
    obtain ⟨hpQ, hprime, -⟩ := by simpa [hSdef] using hp
    exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, by omega⟩
  have hH : (S.card : ℝ) / 2 ≤ ∑ q ∈ Finset.Icc 1 Q, g q := by
    calc (S.card : ℝ) / 2 = ∑ _p ∈ S, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ p ∈ S, g p := Finset.sum_le_sum hg_prime
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, g q :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun q _ _ => hg_nonneg q
  have hSposR : (0 : ℝ) < S.card / 2 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    linarith
  have hnum : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2 := by positivity
  calc (M.card : ℝ) ≤ (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / ∑ q ∈ Finset.Icc 1 Q, g q := hsieve
    _ ≤ (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / (S.card / 2) :=
        div_le_div_of_nonneg_left hnum hSposR hH
    _ = 2 * (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / S.card := by
        field_simp

end ShortIntervalDivisorCountSqrtWindow

open ShortIntervalDivisorCountSqrtWindow in
/-- **Divisors near $\sqrt{an/b}$, with an explicit constant.** Let $a$ and $b$ be positive
integers. For a natural number $n$ and real numbers $X$, $Y$, let $D_n(X, Y)$ be the number of
divisors $d$ of $n$ with $X \le d \le X + Y$, and let $\omega(m)$ be the number of distinct prime
factors of $m$. For all integers $n \ge 1$ and $i \ge 1$, writing $x_0 = \sqrt{an/b}$ and
$w = \omega(4abn)$,

$$D_n\bigl(x_0, \sqrt{i x_0 / b}\bigr) \le 2048 \min\bigl(i, \; i/w + w (\log w)^2\bigr).$$

Source: [Patrick Letendre, *Divisors of an Integer in a Short Interval*
(Proposition 5, p. 14)][letendre2026divisors], which states the bound for coprime $a$ and $b$,
with an unspecified constant depending on $a$ and $b$, and sketches its proof in Section 6. The
bound for all positive $a$ and $b$, with the constant $2048$, is derived here from that
sketch. -/
public theorem shortIntervalDivisorCount_sqrt_window_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) :
    (shortIntervalDivisorCount n (Real.sqrt (a * n / b))
        (Real.sqrt (i * Real.sqrt (a * n / b) / b)) : ℝ) ≤
      2048 * min (i : ℝ) (i / (4 * a * b * n).primeFactors.card +
        (4 * a * b * n).primeFactors.card * Real.log (4 * a * b * n).primeFactors.card ^ 2) := by
  classical
  set x₀ := Real.sqrt (a * n / b : ℝ) with hx₀def
  set h := Real.sqrt (i * x₀ / b) with hhdef
  set w := (4 * a * b * n).primeFactors.card with hwdef
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hx₀pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
  have hx₀sq : x₀ ^ 2 = a * n / b := Real.sq_sqrt (by positivity)
  have hhsq : h ^ 2 = i * x₀ / b := Real.sq_sqrt (by positivity)
  have hA : (a * n : ℝ) = b * x₀ ^ 2 := by
    rw [hx₀sq]
    field_simp
  have hh : b * h ^ 2 = i * x₀ := by
    rw [hhsq]
    field_simp
  -- The divisors in the window and their values.
  set T := n.divisors.filter (fun d : ℕ => x₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ x₀ + h) with hTdef
  have hD : shortIntervalDivisorCount n x₀ h = T.card := rfl
  rw [hD]
  have hmemT {d : ℕ} (hd : d ∈ T) :
      d ∣ n ∧ d ≠ 0 ∧ x₀ ≤ (d : ℝ) ∧ (d : ℝ) ≤ x₀ + h := by
    obtain ⟨hdn, hwin⟩ := Finset.mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hdn
    exact ⟨hdvd, Nat.pos_of_mem_divisors hdn |>.ne', hwin⟩
  have hbounds {d : ℕ} (hd : d ∈ T) :
      2 * b * x₀ ≤ ((value a b n d : ℤ) : ℝ) ∧ ((value a b n d : ℤ) : ℝ) ≤ 2 * b * x₀ + i := by
    obtain ⟨hdvd, hd0, hd₁, hd₂⟩ := hmemT hd
    rw [value_cast hdvd hd0]
    exact value_mem_Icc hbR hx₀pos (by linarith) hA hh hd₁ hd₂
  have hinj : Set.InjOn (value a b n) T := by
    intro d hd d' hd' hval
    obtain ⟨hdvd, hd0, hd₁, -⟩ := hmemT hd
    obtain ⟨hdvd', hd0', hd₁', -⟩ := hmemT hd'
    have hreal : ((value a b n d : ℤ) : ℝ) = ((value a b n d' : ℤ) : ℝ) := by
      exact_mod_cast hval
    rw [value_cast hdvd hd0, value_cast hdvd' hd0', hA] at hreal
    have hdpos : (0 : ℝ) < d := hx₀pos.trans_le hd₁
    have hd'pos : (0 : ℝ) < d' := hx₀pos.trans_le hd₁'
    have hdiv : x₀ ^ 2 / d + d = x₀ ^ 2 / d' + d' := by
      have h1 : b * x₀ ^ 2 / d + b * d = b * (x₀ ^ 2 / d + d) := by ring
      have h2 : b * x₀ ^ 2 / d' + b * d' = b * (x₀ ^ 2 / d' + d') := by ring
      rw [h1, h2] at hreal
      exact mul_left_cancel₀ hbR.ne' hreal
    exact_mod_cast eq_of_sq_div_add_eq hx₀pos hd₁ hd₁' hdiv
  set M := T.image (value a b n) with hMdef
  have hMcard : M.card = T.card := Finset.card_image_of_injOn hinj
  set c : ℤ := ⌈2 * b * x₀⌉ with hcdef
  have hMint : ∀ m ∈ M, c ≤ m ∧ m < c + (i + 1 : ℕ) := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hlo, hhi⟩ := hbounds hd
    refine ⟨Int.ceil_le.mpr hlo, ?_⟩
    have hle : ((value a b n d : ℤ) : ℝ) ≤ (c : ℝ) + i := by
      have := Int.le_ceil (2 * b * x₀)
      linarith
    have hle' : value a b n d ≤ c + i := by exact_mod_cast hle
    push_cast
    omega
  -- The bound `i + 1 ≤ 2 i`.
  have hcardA : (T.card : ℝ) ≤ 2 * i := by
    have hsub : M ⊆ Finset.Icc c (c + i) := fun m hm => by
      obtain ⟨h1, h2⟩ := hMint m hm
      exact Finset.mem_Icc.mpr ⟨h1, by push_cast at h2; omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc, hMcard] at hcard
    have : T.card ≤ i + 1 := by omega
    have : (T.card : ℝ) ≤ i + 1 := by exact_mod_cast this
    linarith
  -- `w ≥ 1`, since `2` divides `4 a b n`.
  have hN0 : 0 < 4 * a * b * n := by positivity
  have hw1 : 1 ≤ w := by
    rw [hwdef]
    apply Finset.card_pos.mpr
    refine ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hN0.ne'⟩⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _) _
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hw0 : (0 : ℝ) < w := by linarith
  have hlog_nonneg : 0 ≤ Real.log w := Real.log_nonneg hwR
  have hiw : (0 : ℝ) ≤ i / w := div_nonneg (by linarith) hw0.le
  -- The bound `i / w + w (log w) ^ 2`, up to the constant.
  have hcardB : (T.card : ℝ) ≤ 2048 * (i / w + w * Real.log w ^ 2) := by
    rcases lt_or_ge w 3 with hw3 | hw3
    · -- For `w ≤ 2`, `2 i ≤ 4 i / w`.
      have hw2 : (w : ℝ) ≤ 2 := by exact_mod_cast (by omega : w ≤ 2)
      have h4 : 2 * (i : ℝ) ≤ 4 * (i / w) := by
        rw [mul_div_assoc', le_div_iff₀ hw0]
        nlinarith
      have : 0 ≤ (w : ℝ) * Real.log w ^ 2 := mul_nonneg hw0.le (sq_nonneg _)
      nlinarith
    · obtain ⟨Q, hQ1, hpi, hQle⟩ := exists_two_mul_le_primeCounting w hw3
      set S := (Finset.range (Q + 1)).filter fun p => p.Prime ∧ ¬ p ∣ 4 * a * b * n with hSdef
      -- At least `w` of the primes up to `Q` do not divide `4 a b n`.
      have hScard : w ≤ S.card := by
        have hsub : Nat.primesLE Q ⊆ S ∪ (4 * a * b * n).primeFactors := by
          intro p hp
          rw [Nat.mem_primesLE] at hp
          by_cases hdvd : p ∣ 4 * a * b * n
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.2, hdvd, hN0.ne'⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.2, hdvd⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Nat.primesLE_card_eq_primeCounting] at this
        omega
      have hSpos : 0 < S.card := by omega
      have hsq : ∀ m ∈ M, ∃ y : ℤ, m ^ 2 - 4 * a * b * n = y ^ 2 := by
        intro m hm
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨_, value_sq_sub (hmemT hd).1⟩
      have hsieve := card_le_of_sieve a b n i Q M c hMint hsq hQ1 hSpos
      rw [hMcard] at hsieve
      have hSR : (w : ℝ) ≤ S.card := by exact_mod_cast hScard
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      have hQsq : (Q : ℝ) ^ 2 ≤ (32 * w * Real.log w) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
      have hnum : (0 : ℝ) ≤ 2 * (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) := by positivity
      calc (T.card : ℝ) ≤ 2 * (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / S.card := hsieve
        _ ≤ 2 * (((i + 1 : ℕ) : ℝ) + (Q : ℝ) ^ 2) / w :=
            div_le_div_of_nonneg_left hnum hw0 hSR
        _ ≤ 2 * (2 * i + (32 * w * Real.log w) ^ 2) / w := by
            apply div_le_div_of_nonneg_right _ hw0.le
            push_cast
            nlinarith
        _ = 4 * (i / w) + 2048 * (w * Real.log w ^ 2) := by
            field_simp
            ring
        _ ≤ 2048 * (i / w + w * Real.log w ^ 2) := by
            nlinarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2048)]
  refine le_min ?_ hcardB
  linarith

-- The coprimality of `a` and `b` in the paper's statement is not needed: the bound
-- `shortIntervalDivisorCount_sqrt_window_le` holds for all positive `a` and `b`.
/-- **Divisors near $\sqrt{an/b}$.** Let $a$ and $b$ be positive integers. For a natural
number $n$ and real numbers $X$, $Y$, let $D_n(X, Y)$ be the number of divisors $d$ of $n$ with
$X \le d \le X + Y$, and let $\omega(m)$ be the number of distinct prime factors of $m$. There is
a constant $C$, depending on $a$ and $b$, such that for all integers $n \ge 1$ and $i \ge 1$,
writing $x_0 = \sqrt{an/b}$ and $w = \omega(4abn)$,
$$D_n\bigl(x_0, \sqrt{i x_0 / b}\bigr) \le C \min\bigl(i, \; i/w + w (\log w)^2\bigr).$$

Letendre (Proposition 5) assumes $\gcd(a, b) = 1$; the bound for arbitrary positive integers $a$
and $b$ is derived here.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Proposition 5 (`integers-2026-A115-prop-5`, journal version). -/
public theorem exists_shortIntervalDivisorCount_sqrt_window_le (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 1 ≤ i →
      (shortIntervalDivisorCount n (Real.sqrt (a * n / b))
          (Real.sqrt (i * Real.sqrt (a * n / b) / b)) : ℝ) ≤
        C * min (i : ℝ) (i / (4 * a * b * n).primeFactors.card +
          (4 * a * b * n).primeFactors.card * Real.log (4 * a * b * n).primeFactors.card ^ 2) :=
  ⟨2048, fun n hn i hi => shortIntervalDivisorCount_sqrt_window_le a b ha hb n hn i hi⟩

end MetaMathlibExt
