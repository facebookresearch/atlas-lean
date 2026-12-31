/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded radial modes in a sector

Let the sector have opening angle α > 0, and fix a positive integer n and a radius a > 0.
For ν = nπ/α, consider the radial factor R(r) = A r^ν + B r^(−ν) with real coefficients.
A bound on |R| throughout (0, a) forces B = 0. A bound on |R| throughout (a, ∞) forces
A = 0. Each condition concerns just one end of the radial range.

## References

* [V. Ivrii, *Partial Differential Equations* (§6.5.2, p. 233, (6.5.13) and cases (a)–(b)
  following (6.5.14))][ivrii2021pde].
-/

open Set

namespace SectorMode

/-- **Bounded-end selection for a sector mode.** For a positive opening angle `α`,
a positive integer `n` and `ν = nπ/α`, consider the real radial factor
`A r^ν + B r^(−ν)`. Given `a > 0`, boundedness on `(0, a)` forces `B = 0`,
and boundedness on `(a, ∞)` forces `A = 0`. Each implication assumes only its own bound.

Source: [V. Ivrii, *Partial Differential Equations* (§6.5.2, p. 233, (6.5.13)
and cases (a)–(b) following (6.5.14))][ivrii2021pde]. -/
public lemma bounded_end_selection {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    let ν := (n : ℝ) * Real.pi / α
    ((∃ M : ℝ, ∀ r ∈ Ioo 0 a, |A * r ^ ν + B * r ^ (-ν)| ≤ M) → B = 0) ∧
    ((∃ M : ℝ, ∀ r ∈ Ioi a, |A * r ^ ν + B * r ^ (-ν)| ≤ M) → A = 0) := by
  intro ν
  have hν : 0 < ν := div_pos (mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos) hα
  have exterior (b : ℝ) (hb : 0 < b) (X Y : ℝ)
      (h : ∃ M : ℝ, ∀ r ∈ Ioi b, |X * r ^ ν + Y * r ^ (-ν)| ≤ M) : X = 0 := by
    obtain ⟨M, hM⟩ := h
    by_contra hX
    -- Choose t = r^ν so large that the decaying term cannot cancel the growing term.
    obtain ⟨t, ht⟩ := exists_gt (max (max 1 (b ^ ν)) ((M + |Y|) / |X|))
    obtain ⟨htb, hsize⟩ := max_lt_iff.mp ht
    obtain ⟨ht₁, hbt⟩ := max_lt_iff.mp htb
    have ht₀ := zero_lt_one.trans ht₁
    have hr : b < t ^ ν⁻¹ := (Real.lt_rpow_inv_iff_of_pos hb.le ht₀.le hν).mpr hbt
    have hsum := hM (t ^ ν⁻¹) hr
    rw [Real.rpow_neg (hb.trans hr).le, Real.rpow_inv_rpow ht₀.le hν.ne'] at hsum
    have hsmall : |Y * t⁻¹| ≤ |Y| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht₀)]
      exact mul_le_of_le_one_right (abs_nonneg Y) (inv_le_one_of_one_le₀ ht₁.le)
    have hlarge : M + |Y| < |X * t| := by
      rw [abs_mul, abs_of_pos ht₀]
      exact (div_lt_iff₀' (abs_pos.mpr hX)).mp hsize
    apply hlarge.not_ge
    calc
      |X * t| = |X * t + Y * t⁻¹ - Y * t⁻¹| := by rw [add_sub_cancel_right]
      _ ≤ |X * t + Y * t⁻¹| + |Y * t⁻¹| := abs_sub _ _
      _ ≤ M + |Y| := add_le_add hsum hsmall
  constructor
  · rintro ⟨M, hM⟩
    -- Inverting the radius interchanges the two powers.
    refine exterior a⁻¹ (inv_pos.mpr ha) B A ⟨M, ?_⟩
    intro r hr
    have hr₀ : 0 < r := (inv_pos.mpr ha).trans hr
    have h := hM r⁻¹ ⟨inv_pos.mpr hr₀, inv_lt_of_inv_lt₀ ha hr⟩
    rw [← Real.rpow_neg_eq_inv_rpow r ν, ← Real.rpow_neg_eq_inv_rpow r (-ν),
      neg_neg, add_comm] at h
    exact h
  · exact exterior a ha A B

end SectorMode
