/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# Sublevel sets of monotone quasiconvex compositions

Let `g₁` be convex and `g₂` concave on a set `s` (convexity of `s` is part of `ConvexOn`),
and let `h : ℝ → ℝ → ℝ` be nondecreasing in its
first argument, nonincreasing in its second, and quasiconvex. Then every sublevel set
`{x ∈ s | h (g₁ x) (g₂ x) ≤ r}` is convex.

## Main declarations

* `Convex.convex_sep_comp_convexOn_concaveOn_le`
-/

@[expose] public section

namespace Convex

/-- For convex `g₁`, concave `g₂` on `s` and `h` nondecreasing in the first argument,
nonincreasing in the second and quasiconvex, `{x ∈ s | h (g₁ x) (g₂ x) ≤ r}` is convex
for every `r`.
No separate convexity hypothesis on `s` is needed: `ConvexOn ℝ s g₁` already includes it. -/
theorem convex_sep_comp_convexOn_concaveOn_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E}
    {g₁ g₂ : E → ℝ} {h : ℝ → ℝ → ℝ}
    (hg₁ : ConvexOn ℝ s g₁)
    (hg₂ : ConcaveOn ℝ s g₂)
    (h_incr : ∀ (a b c : ℝ), a ≤ b → h a c ≤ h b c)
    (h_decr : ∀ (a b c : ℝ), b ≤ c → h a c ≤ h a b)
    (h_qcvx : ∀ (u₁ v₁ u₂ v₂ a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      h (a * u₁ + b * u₂) (a * v₁ + b * v₂) ≤ max (h u₁ v₁) (h u₂ v₂)) :
    ∀ (r : ℝ), Convex ℝ {x ∈ s | h (g₁ x) (g₂ x) ≤ r} := by
  intro r x hx y hy a b ha hb hab
  obtain ⟨hxs, hxr⟩ := hx
  obtain ⟨hys, hyr⟩ := hy
  refine ⟨hg₁.1 hxs hys ha hb hab, ?_⟩
  have hg₁_ineq := hg₁.2 hxs hys ha hb hab
  have hg₂_ineq := hg₂.2 hxs hys ha hb hab
  simp only [smul_eq_mul] at hg₁_ineq hg₂_ineq
  calc h (g₁ (a • x + b • y)) (g₂ (a • x + b • y))
      ≤ h (a * g₁ x + b * g₁ y) (g₂ (a • x + b • y)) :=
        h_incr _ _ _ hg₁_ineq
    _ ≤ h (a * g₁ x + b * g₁ y) (a * g₂ x + b * g₂ y) :=
        h_decr _ _ _ hg₂_ineq
    _ ≤ max (h (g₁ x) (g₂ x)) (h (g₁ y) (g₂ y)) :=
        h_qcvx _ _ _ _ _ _ ha hb hab
    _ ≤ r := max_le hxr hyr

end Convex
