/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Convex increasing functions preserve antitone supermodularity

Let `g` be an antitone real function on a lattice with `g (a ⊔ b) + g (a ⊓ b) ≥ g a + g b`,
and let `f : ℝ → ℝ` be convex and monotone. Then `f ∘ g` satisfies the same inequality. Since `g`
is antitone, `g a` and `g b` lie between `g (a ⊔ b)` and `g (a ⊓ b)`; convexity bounds `f (g a)` and
`f (g b)` by chords, and monotonicity absorbs the increase of the sum. The argument is pointwise:
for a pair `a, b` it uses the inequality for `g` only at `(a, b)`, and convexity and monotonicity
of `f` only on the interval `[g (a ⊔ b), g (a ⊓ b)]`.

## Main results

* `ConvexOn.comp_sup_add_comp_inf_ge`
-/

@[expose] public section

open Set

namespace ConvexOn

/-- Let `g` be antitone, let `a, b` satisfy `g (a ⊔ b) + g (a ⊓ b) ≥ g a + g b`, and let `f` be
convex and monotone on the interval `[g (a ⊔ b), g (a ⊓ b)]`. Then
`f (g (a ⊔ b)) + f (g (a ⊓ b)) ≥ f (g a) + f (g b)`. The case of `f` convex and monotone on all of
`ℝ` and `g` supermodular at every pair is a special case. -/
theorem comp_sup_add_comp_inf_ge {α : Type*} [Lattice α] {g : α → ℝ} {f : ℝ → ℝ}
    (a b : α)
    (hf_convex : ConvexOn ℝ (Icc (g (a ⊔ b)) (g (a ⊓ b))) f)
    (hf_mono : MonotoneOn f (Icc (g (a ⊔ b)) (g (a ⊓ b))))
    (hg_anti : Antitone g)
    (hg_super : g (a ⊔ b) + g (a ⊓ b) ≥ g a + g b) :
    f (g (a ⊔ b)) + f (g (a ⊓ b)) ≥ f (g a) + f (g b) := by
  set p := g (a ⊔ b)
  set q := g (a ⊓ b)
  have hp_le_ga : p ≤ g a := hg_anti le_sup_left
  have hp_le_gb : p ≤ g b := hg_anti le_sup_right
  have hga_le_q : g a ≤ q := hg_anti inf_le_left
  have hgb_le_q : g b ≤ q := hg_anti inf_le_right
  have hpq : p ≤ q := le_trans hp_le_ga hga_le_q
  have hsum : g a + g b ≤ p + q := hg_super
  have hpI : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have hqI : q ∈ Icc p q := ⟨hpq, le_rfl⟩
  by_cases hpq_eq : p = q
  · have hga_eq : g a = p := le_antisymm (hpq_eq ▸ hga_le_q) hp_le_ga
    have hgb_eq : g b = p := le_antisymm (hpq_eq ▸ hgb_le_q) hp_le_gb
    simp [hga_eq, hgb_eq, hpq_eq]
  · have hpq_lt : p < q := lt_of_le_of_ne hpq hpq_eq
    have hpq_pos : (0 : ℝ) < q - p := sub_pos.mpr hpq_lt
    have hpq_ne : q - p ≠ 0 := ne_of_gt hpq_pos
    have hconv_a : (q - p) * f (g a) ≤ (q - g a) * f p + (g a - p) * f q := by
      have h1 : g a = ((q - g a) / (q - p)) * p + ((g a - p) / (q - p)) * q := by
        field_simp; ring
      have h2 : (q - g a) / (q - p) + (g a - p) / (q - p) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hpq_ne]; ring
      have h3 : 0 ≤ (q - g a) / (q - p) := div_nonneg (sub_nonneg.mpr hga_le_q) hpq_pos.le
      have h4 : 0 ≤ (g a - p) / (q - p) := div_nonneg (sub_nonneg.mpr hp_le_ga) hpq_pos.le
      have hc := hf_convex.2 hpI hqI h3 h4 h2
      simp only [smul_eq_mul] at hc
      have heq : f (g a) ≤ (q - g a) / (q - p) * f p + (g a - p) / (q - p) * f q := by
        calc f (g a) = f (((q - g a) / (q - p)) * p + ((g a - p) / (q - p)) * q) := congrArg f h1
          _ ≤ _ := hc
      calc (q - p) * f (g a) ≤ (q - p) * ((q - g a) / (q - p) * f p + (g a - p) / (q - p) * f q) :=
            mul_le_mul_of_nonneg_left heq hpq_pos.le
        _ = (q - g a) * f p + (g a - p) * f q := by field_simp
    have hconv_b : (q - p) * f (g b) ≤ (q - g b) * f p + (g b - p) * f q := by
      have h1 : g b = ((q - g b) / (q - p)) * p + ((g b - p) / (q - p)) * q := by
        field_simp; ring
      have h2 : (q - g b) / (q - p) + (g b - p) / (q - p) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hpq_ne]; ring
      have h3 : 0 ≤ (q - g b) / (q - p) := div_nonneg (sub_nonneg.mpr hgb_le_q) hpq_pos.le
      have h4 : 0 ≤ (g b - p) / (q - p) := div_nonneg (sub_nonneg.mpr hp_le_gb) hpq_pos.le
      have hc := hf_convex.2 hpI hqI h3 h4 h2
      simp only [smul_eq_mul] at hc
      have heq : f (g b) ≤ (q - g b) / (q - p) * f p + (g b - p) / (q - p) * f q := by
        calc f (g b) = f (((q - g b) / (q - p)) * p + ((g b - p) / (q - p)) * q) := congrArg f h1
          _ ≤ _ := hc
      calc (q - p) * f (g b) ≤ (q - p) * ((q - g b) / (q - p) * f p + (g b - p) / (q - p) * f q) :=
            mul_le_mul_of_nonneg_left heq hpq_pos.le
        _ = (q - g b) * f p + (g b - p) * f q := by field_simp
    have hfp_le_fq : f p ≤ f q := hf_mono hpI hqI hpq
    have hcoeff_nonneg : 0 ≤ p + q - (g a + g b) := by linarith
    suffices h : (q - p) * (f (g a) + f (g b)) ≤ (q - p) * (f p + f q) by
      have := le_of_mul_le_mul_left h hpq_pos
      linarith
    have sum_ineq : (q - p) * (f (g a) + f (g b)) ≤
        (2 * q - g a - g b) * f p + (g a + g b - 2 * p) * f q := by linarith
    have target : (2 * q - g a - g b) * f p + (g a + g b - 2 * p) * f q ≤
        (q - p) * (f p + f q) := by nlinarith [mul_le_mul_of_nonneg_left hfp_le_fq hcoeff_nonneg]
    linarith

end ConvexOn
