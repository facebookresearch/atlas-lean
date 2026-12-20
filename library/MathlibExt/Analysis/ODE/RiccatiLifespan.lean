/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite lifespan for a scalar Riccati inequality

A real function starting below zero and satisfying `u' ≤ -u² / d`, with `d > 0`,
can remain regular for at most `d / |u a|` units of time. For the null expansion of a
hypersurface-orthogonal congruence, `d` is the screen dimension. The estimate is scalar:
it does not assert the Raychaudhuri equation, existence of a focal point, or incompleteness.

Reference: E. Witten, *Light Rays, Singularities, and All That*, §5.4, (5.14)–(5.15),
<https://arxiv.org/abs/1901.03928v6>.
-/

public section

open Set

/-- Let `d > 0` and `u a < 0`. If `u` is continuous on `[a, t]` and at each `x ∈ (a, t)`
has derivative `v x ≤ -(u x)² / d`, then `t - a < d / |u a|`. The right endpoint is
included in the continuity assumption, not the derivative assumption. -/
theorem riccati_sub_lt_of_neg {u v : ℝ → ℝ} {a t d : ℝ} (hd : 0 < d)
    (ha : u a < 0) (hc : ContinuousOn u (Icc a t))
    (hv : ∀ x ∈ Ioo a t, HasDerivAt u (v x) x)
    (hle : ∀ x ∈ Ioo a t, v x ≤ -(u x ^ 2) / d) : t - a < d / |u a| := by
  by_cases hat : a ≤ t
  swap
  · exact (sub_neg.mpr (lt_of_not_ge hat)).trans (div_pos hd (abs_pos.mpr ha.ne))
  have hanti : AntitoneOn u (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a t) hc
    · rw [interior_Icc]
      exact fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hv x hx).deriv]
      exact (hle x hx).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hd.le)
  have hneg : ∀ x ∈ Icc a t, u x < 0 := fun x hx ↦
    (hanti ⟨le_rfl, hat⟩ hx hx.1).trans_lt ha
  have hi : ∀ x ∈ Ioo a t, HasDerivAt (fun y ↦ (u y)⁻¹) (-(v x) / (u x) ^ 2) x :=
    fun x hx ↦ (hv x hx).inv (hneg x (Ioo_subset_Icc_self hx)).ne
  have hcmp := (convex_Icc a t).mul_sub_le_image_sub_of_le_deriv
    (f := fun y ↦ (u y)⁻¹) (hc.inv₀ fun x hx ↦ (hneg x hx).ne) (C := d⁻¹)
    (by rw [interior_Icc]; exact fun x hx ↦ (hi x hx).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      rw [(hi x hx).deriv]
      have hp := sq_pos_of_neg (hneg x (Ioo_subset_Icc_self hx))
      have hx' := (le_div_iff₀ hd).mp (hle x hx)
      rw [le_div_iff₀ hp, inv_mul_eq_div, div_le_iff₀ hd]
      linarith) a ⟨le_rfl, hat⟩ t ⟨hat, le_rfl⟩ hat
  have ht := inv_lt_zero.mpr (hneg t ⟨hat, le_rfl⟩)
  rw [inv_mul_eq_div] at hcmp
  have hlt : (t - a) / d < -(u a)⁻¹ := by linarith
  rw [div_lt_iff₀ hd] at hlt
  rw [abs_of_neg ha, div_neg, div_eq_mul_inv]
  linarith only [hlt]

/-- Let `d > 0` and `u a < 0`. If `u` is continuous on `[a, b)` and at each `x ∈ (a, b)`
has derivative `v x ≤ -(u x)² / d`, then `b - a ≤ d / |u a|`. For `a < b`, equality is attained
by `u x = d / (x - b)` on `[a, b)`, which has no finite limit at `b` from the left. -/
theorem riccati_lifespan_le_of_neg {u v : ℝ → ℝ} {a b d : ℝ} (hd : 0 < d) (ha : u a < 0)
    (hc : ContinuousOn u (Ico a b)) (hv : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x)
    (hle : ∀ x ∈ Ioo a b, v x ≤ -(u x ^ 2) / d) : b - a ≤ d / |u a| := by
  by_contra! h
  let t := a + d / |u a|
  have htb : t < b := by dsimp [t]; linarith
  have hsub : Ioo a t ⊆ Ioo a b := fun _ hx ↦ ⟨hx.1, hx.2.trans htb⟩
  have hlt := riccati_sub_lt_of_neg hd ha
    (hc.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt htb⟩)
    (fun x hx ↦ hv x (hsub hx)) (fun x hx ↦ hle x (hsub hx))
  dsimp [t] at hlt
  linarith
