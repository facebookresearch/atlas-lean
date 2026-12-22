/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Irreducible factorizations of different lengths in a quadratic order

## References

* K. Conrad, *Factoring in quadratic fields*, §3.
-/

namespace Zsqrtd
private abbrev R := Zsqrtd (-14)

private lemma norm14 (x : R) : x.norm = x.re^2 + 14*x.im^2 := by
  change x.re*x.re-(-14)*x.im*x.im = _; ring

private lemma large_im {x : R} (hx : x.im ≠ 0) : 14 ≤ x.norm := by
  have ht : 1 ≤ x.im^2 := by have := sq_pos_of_ne_zero hx; omega
  rw [norm14]; nlinarith [sq_nonneg x.re]

private lemma small_factor (x : R) (hx : x.norm ≠ 0) (h : x.norm ≤ 3) : IsUnit x := by
  have hi : x.im = 0 := by by_contra H; have := large_im H; omega
  rw [← norm_eq_one_iff' (by decide)]
  rw [norm14, hi] at h hx ⊢
  have hb : -1 ≤ x.re ∧ x.re ≤ 1 := by
    constructor <;> by_contra! H
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x.re+2 ≤ 0 by omega)
        (show x.re-2 ≤ 0 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ x.re-2 by omega) (show 0 ≤ x.re+2 by omega)]
  obtain ⟨hl,hu⟩ := hb; interval_cases h' : x.re <;> norm_num at *

private lemma three_irred : Irreducible (3 : R) := by
  constructor
  · rw [← norm_eq_one_iff' (by decide)]; decide
  · intro a b he
    have H := congrArg Zsqrtd.norm he
    change (9 : ℤ) = (a*b).norm at H; rw [norm_mul] at H
    have ha : a.norm ≠ 0 := by intro hh; rw [hh,zero_mul] at H; contradiction
    have hb : b.norm ≠ 0 := by intro hh; rw [hh,mul_zero] at H; contradiction
    by_cases h : a.norm ≤ 3
    · exact Or.inl (small_factor a ha h)
    · apply Or.inr; apply small_factor b hb
      by_contra! ht
      have H' := mul_le_mul_of_nonneg_right (show (4 : ℤ) ≤ a.norm by omega)
        (show 0 ≤ b.norm by omega)
      nlinarith

private lemma real_factor {a b z : R} (h : z = a * b) (ha : a.im = 0)
    (hz : IsCoprime z.re z.im) : IsUnit a := by
  obtain ⟨u,v,huv⟩ := hz
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  rw [re_mul, ha] at hr; rw [im_mul, ha] at hi
  have hg : IsUnit a.re := isUnit_iff_dvd_one.mpr ⟨u*b.re+v*b.im, by
    rw [← huv, hr, hi]; ring⟩
  rw [← norm_eq_one_iff' (by decide), norm14, ha]; rcases Int.isUnit_iff.mp hg with h | h <;>
    rw [h] <;> norm_num

private lemma large_irred (z : R) (hn : z.norm = 81) (hc : IsCoprime z.re z.im) :
    Irreducible z := by
  constructor
  · rw [← norm_eq_one_iff' (by decide), hn]; decide
  · intro a b he
    by_cases ha : a.im = 0
    · exact Or.inl (real_factor he ha hc)
    by_cases hb : b.im = 0
    · exact Or.inr (real_factor (he.trans (mul_comm _ _)) hb hc)
    have H : a.norm*b.norm = 81 := (norm_mul _ _).symm.trans ((congrArg norm he).symm.trans hn)
    have hu := mul_le_mul_of_nonneg_right (large_im ha) (show 0 ≤ b.norm by linarith [large_im hb])
    exfalso; nlinarith [large_im hb]

/-- **Irreducible factorizations of lengths four and two.** In $\mathbb Z[\sqrt{-14}]$ the
integer $81$ equals both $3^4$ and $(5+2\sqrt{-14})(5-2\sqrt{-14})$. The element $3$ and
both factors in the second product are irreducible, so these lengths are genuinely different.

Source: K. Conrad, [*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf), §3, Examples 3.14 and 3.18, pp. 5–6, (3.5). -/
public theorem minusFourteen_factorizations :
    let a : Zsqrtd (-14) := ⟨5, 2⟩
    let b : Zsqrtd (-14) := ⟨5, -2⟩
    (3 : Zsqrtd (-14)) ^ 4 = 81 ∧ a * b = 81 ∧ Irreducible (3 : Zsqrtd (-14)) ∧
      Irreducible a ∧ Irreducible b := by
  exact ⟨by decide, by decide, three_irred, large_irred _ (by decide) ⟨1,-2,by decide⟩,
    large_irred _ (by decide) ⟨1,2,by decide⟩⟩

end Zsqrtd
