/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Roundoff in binary addition and subtraction

`abs_nearest_roundoff_le_min_and_isFloat` bounds the signed error of any nearest
rounding and shows that the error is representable at the original precision.

The result uses the unbounded-exponent binary model and applies to every nearest
representable value, so it does not depend on a tie-breaking rule.

Source: J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates*, report CMU-CS-96-140R (1997), §2.2, Lemma 1 and Corollary 2,
[printed p. 5](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf#page=9).
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

section Helpers

variable {p : ℕ} {a b r x : ℝ}

private lemma alignExponent {m d e : ℤ} (hx : x = m * 2 ^ d) (he : e ≤ d) :
    ∃ k : ℤ, x = k * 2 ^ e := by
  refine ⟨m * 2 ^ (d - e).toNat, ?_⟩
  rw [hx, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast,
    ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (sub_nonneg.mpr he), sub_add_cancel]

private lemma fitsSignificand {k m e : ℤ} (hm : |m| < 2 ^ p)
    (h : |(k : ℝ) * 2 ^ e| ≤ |(m : ℝ) * 2 ^ e|) : |k| < 2 ^ p := by
  rw [abs_mul, abs_mul, abs_of_pos (two_zpow_pos (K := ℝ) e)] at h
  have hkm : |(k : ℝ)| ≤ |(m : ℝ)| := le_of_mul_le_mul_right h (two_zpow_pos e)
  exact lt_of_le_of_lt (by exact_mod_cast hkm) hm

private lemma error_le_rounded (hp : 1 ≤ p)
    (hn : ∀ f : ℝ, IsFloat p f → |r - x| ≤ |f - x|) : |r - x| ≤ |r| := by
  have hu : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 / 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have h := (hn _ (isFloat_fl hp x)).trans ((abs_fl_sub_le (p := p) x).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg x)))
  have ht := abs_sub_le x r 0
  rw [sub_zero, sub_zero, abs_sub_comm x r] at ht
  linarith

private lemma sum_error (hp : 1 ≤ p) (ha : IsFloat p a) (hb : IsFloat p b)
    (hr : IsFloat p r) (hn : ∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) :
    |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b)) := by
  have h₁ : |r - (a + b)| ≤ |a| := by
    simpa [show b - (a + b) = -a by ring] using hn b hb
  have h₂ : |r - (a + b)| ≤ |b| := by
    simpa [show a - (a + b) = -b by ring] using hn a ha
  refine ⟨le_min h₁ h₂, ?_⟩
  have h₃ := error_le_rounded hp hn
  obtain ⟨ma, ea, hma, ha'⟩ := ha
  obtain ⟨mb, eb, hmb, hb'⟩ := hb
  obtain ⟨mr, er, hmr, hr'⟩ := hr
  -- At the smallest exponent, all three values are integer multiples of the same unit.
  let e := min (min ea eb) er
  obtain ⟨i, hi⟩ := alignExponent (e := e) ha' (by omega)
  obtain ⟨j, hj⟩ := alignExponent (e := e) hb' (by omega)
  obtain ⟨l, hl⟩ := alignExponent (e := e) hr' (by omega)
  have he : r - (a + b) = ((l - (i + j) : ℤ) : ℝ) * 2 ^ e := by
    rw [hl, hi, hj, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  refine ⟨_, e, ?_, he⟩
  -- The value attaining the minimum bounds the error in these same units.
  rcases show e = ea ∨ e = eb ∨ e = er by omega with h | h | h
  · apply fitsSignificand (e := e) hma
    rwa [← he, h, ← ha']
  · apply fitsSignificand (e := e) hmb
    rwa [← he, h, ← hb']
  · apply fitsSignificand (e := e) hmr
    rwa [← he, h, ← hr']

end Helpers

/-- **The roundoff error of a binary sum or difference is small and representable.** For
$p$-bit floats $a,b$, the signed error of any nearest $p$-bit rounding of $a+b$ has magnitude
at most $\min(|a|,|b|)$ and is itself a $p$-bit float. The same holds for $a-b$. Exponents
are unbounded, and either nearest value is allowed in a tie. -/
public theorem abs_nearest_roundoff_le_min_and_isFloat (p : ℕ) (hp : 1 ≤ p)
    (a b : ℝ) (ha : IsFloat p a) (hb : IsFloat p b) :
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a + b)| ≤ |f - (a + b)|) →
        |r - (a + b)| ≤ min |a| |b| ∧ IsFloat p (r - (a + b))) ∧
    (∀ r : ℝ, IsFloat p r →
      (∀ f : ℝ, IsFloat p f → |r - (a - b)| ≤ |f - (a - b)|) →
        |r - (a - b)| ≤ min |a| |b| ∧ IsFloat p (r - (a - b)))
    := by
  constructor
  · exact fun _ hr hn => sum_error hp ha hb hr hn
  · have hneg : IsFloat p (-b) := by
      obtain ⟨m, e, hm, rfl⟩ := hb
      exact ⟨-m, e, by simpa using hm, by simp⟩
    intro r hr hn
    rw [sub_eq_add_neg a b] at hn ⊢
    simpa only [abs_neg] using sum_error hp ha hneg hr hn

end Cslib.Algorithms.Lean.FloatingPoint
