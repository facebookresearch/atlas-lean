/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signs of rectangular second differences

Two increments with opposite orientations reverse the convexity inequality. No
monotonicity or differentiability assumption on the function is needed.
-/

@[expose] public section

open Set SignType

/-- For a real function convex on the closed interval between `x` and `x + a + b`, translating
an increment `a` by an increment `b` of the same sign (`0 ≤ a * b`) cannot decrease it: the
rectangular second difference is nonnegative. Either increment may be zero. Convexity on the whole
line with nonnegative increments is a special case.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods,
Eqs. (16)–(17), https://doi.org/10.1371/journal.pgen.1012073; weak form derived here. -/
theorem ConvexOn.mixedDifference_nonneg {f : ℝ → ℝ} (x : ℝ) {a b : ℝ}
    (hf : ConvexOn ℝ (uIcc x (x + a + b)) f) (hab : 0 ≤ a * b) :
    0 ≤ f (x + a + b) - f (x + a) - f (x + b) + f x := by
  -- Nonnegative increments, with convexity on `Icc x (x + a + b)`.
  have key : ∀ (y : ℝ) {a b : ℝ}, ConvexOn ℝ (Icc y (y + a + b)) f → 0 ≤ a → 0 ≤ b →
      0 ≤ f (y + a + b) - f (y + a) - f (y + b) + f y := by
    intro y a b hf ha hb
    rcases ha.eq_or_lt with rfl | ha
    · simp
    rcases hb.eq_or_lt with rfl | hb
    · simp
    have hy : y ∈ Icc y (y + a + b) := ⟨le_rfl, by linarith⟩
    have hy' : y + a + b ∈ Icc y (y + a + b) := ⟨by linarith, le_rfl⟩
    have h₁ := hf.secant_mono_aux1 hy hy' (show y < y + a by linarith) (by linarith)
    have h₂ := hf.secant_mono_aux1 hy hy' (show y < y + b by linarith) (by linarith)
    by_contra! h
    nlinarith only [h₁, h₂, mul_neg_of_pos_of_neg (add_pos ha hb) h]
  rcases le_total 0 a with ha | ha
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hab ha
    rw [uIcc_of_le (by linarith)] at hf
    exact key x hf ha.le hb
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hab ha
    -- Both increments nonpositive: translate to `x + a + b` with increments `-a, -b`.
    have hI : Icc (x + a + b) (x + a + b + -a + -b) = uIcc x (x + a + b) := by
      rw [uIcc_of_ge (by linarith)]; congr 1; ring
    have h := key (x + a + b) (by rw [hI]; exact hf) (neg_nonneg.mpr ha.le) (neg_nonneg.mpr hb)
    ring_nf at h ⊢
    linarith

/-- For any convex real function on the line and any two oriented real steps, a nonzero
rectangular second difference has the product of the two step signs. Unlike the strictly
convex case, the difference can vanish even when both steps are nonzero.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods, Eqs. (16)–(17),
https://doi.org/10.1371/journal.pgen.1012073; non-strict curvature version derived here. -/
theorem ConvexOn.sign_mixedDifference_of_ne_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (x a b : ℝ) (hn : f (x + a + b) - f (x + a) - f (x + b) + f x ≠ 0) :
    sign (f (x + a + b) - f (x + a) - f (x + b) + f x) = sign a * sign b := by
  have hf' : ∀ y c d : ℝ, ConvexOn ℝ (uIcc y (y + c + d)) f := fun _ _ _ =>
    hf.subset (subset_univ _) (convex_uIcc _ _)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_nonneg (x + a + b) (hf' _ _ _)
        (mul_nonneg (neg_nonneg.mpr ha.le) (neg_nonneg.mpr hb.le))
      ring_nf at h hn ⊢
      rw [sign_pos (lt_of_le_of_ne (by linarith only [h]) hn.symm),
        sign_neg ha, sign_neg hb]; decide
    · simp
    · have h := mixedDifference_nonneg (x + a) (hf' _ _ _)
        (mul_nonneg (neg_nonneg.mpr ha.le) hb.le)
      ring_nf at h hn ⊢
      rw [sign_neg (lt_of_le_of_ne (by linarith only [h]) hn), sign_neg ha, sign_pos hb]; decide
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_nonneg (x + b) (hf' _ _ _)
        (mul_nonneg ha.le (neg_nonneg.mpr hb.le))
      ring_nf at h hn ⊢
      rw [sign_neg (lt_of_le_of_ne (by linarith only [h]) hn), sign_pos ha, sign_neg hb]; decide
    · simp
    · rw [sign_pos (lt_of_le_of_ne (mixedDifference_nonneg x (hf' _ _ _)
          (mul_nonneg ha.le hb.le)) hn.symm), sign_pos ha, sign_pos hb]; decide

private theorem mixedDifference_pos {f : ℝ → ℝ} (x : ℝ) {a b : ℝ}
    (hf : StrictConvexOn ℝ (Icc x (x + a + b)) f) (ha : 0 < a) (hb : 0 < b) :
    0 < f (x + a + b) - f (x + a) - f (x + b) + f x := by
  have hx : x ∈ Icc x (x + a + b) := ⟨le_rfl, by linarith⟩
  have hy : x + a + b ∈ Icc x (x + a + b) := ⟨by linarith, le_rfl⟩
  have h₁ := hf.secant_strict_mono_aux1 hx hy (show x < x + a by linarith) (by linarith)
  have h₂ := hf.secant_strict_mono_aux1 hx hy (show x < x + b by linarith) (by linarith)
  by_contra! h
  nlinarith only [h₁, h₂, mul_nonpos_of_nonneg_of_nonpos (add_pos ha hb).le h]

/-- For a strictly convex real function on the whole line, the sign of the rectangular
second difference with real increments `a, b` at any `x` is the product of their signs,
including zero increments. No differentiability or monotonicity is required.

Sources: Sadowski, Dahl, Zaitlen and Border, *The geometry of G × E*, Methods,
Eqs. (16)–(17), https://doi.org/10.1371/journal.pgen.1012073; oriented form derived here. -/
theorem StrictConvexOn.sign_mixedDifference {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (x a b : ℝ) : sign (f (x + a + b) - f (x + a) - f (x + b) + f x) = sign a * sign b := by
  have hf' : ∀ y c d : ℝ, StrictConvexOn ℝ (Icc y (y + c + d)) f := fun _ _ _ =>
    hf.subset (subset_univ _) (convex_Icc _ _)
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_pos (x + a + b) (hf' _ _ _) (neg_pos.mpr ha) (neg_pos.mpr hb)
      ring_nf at h ⊢
      rw [sign_pos (by linarith only [h]), sign_neg ha, sign_neg hb]; decide
    · simp
    · have h := mixedDifference_pos (x + a) (hf' _ _ _) (neg_pos.mpr ha) hb
      ring_nf at h ⊢
      rw [sign_neg (by linarith only [h]), sign_neg ha, sign_pos hb]; decide
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h := mixedDifference_pos (x + b) (hf' _ _ _) ha (neg_pos.mpr hb)
      ring_nf at h ⊢
      rw [sign_neg (by linarith only [h]), sign_pos ha, sign_neg hb]; decide
    · simp
    · rw [sign_pos (mixedDifference_pos x (hf' _ _ _) ha hb), sign_pos ha, sign_pos hb]; decide
