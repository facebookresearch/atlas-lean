/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Splitting an order interval under addition in real `L^p`

In a real `L^p` space of a Radon measure on `ℝ^n`, an element `g` with `0 ≤ g ≤ f + h`, where
`f, h ≥ 0`, splits as `g = g ⊓ f + (g - g ⊓ f)` with `0 ≤ g ⊓ f ≤ f` and `0 ≤ g - g ⊓ f ≤ h`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- **Splitting an order interval under addition in real $L^p$.** Let $\mu$ be a positive Radon
measure on $\mathbb{R}^n$, here a regular measure (`MeasureTheory.Measure.Regular`) on the Borel
sets of `EuclideanSpace ℝ (Fin n)`, let $1 \le p < \infty$, and let
$E = L^p(\mathbb{R}^n, \mu; \mathbb{R})$ be the real $L^p$ space (`MeasureTheory.Lp ℝ p μ`), whose
order is the order of representatives $\mu$-almost everywhere. If $f, h, g \in E$ satisfy
$f, h \ge 0$ and $0 \le g \le f + h$, then the pointwise minimum $g_1 = \min\{g, f\}$, here
`g ⊓ f`, and the remainder $g_2 = g - g_1$, here `g - g ⊓ f`, belong to $E$ and satisfy

$$g = g_1 + g_2, \qquad 0 \le g_1 \le f, \qquad 0 \le g_2 \le h.$$

The pointwise minimum is the lattice infimum of `Lp ℝ p μ`, which Mathlib's
`MeasureTheory.Lp.coeFn_inf` identifies almost everywhere with the pointwise minimum of
representatives; that $g_1$ and $g_2$ belong to $E$ is their type. Mathlib's lattice-ordered
group lemmas give the proof: `add_sub_cancel` the sum, `le_inf` and `inf_le_right` the bounds on
$g_1$, `sub_nonneg` and `inf_le_left` the lower bound on $g_2$, and `sub_inf` rewrites $g_2$ as
$(g - g) \sqcup (g - f) = 0 \sqcup (g - f)$, which `sup_le` bounds by $h$. The hypotheses that
$\mu$ is regular and that $1 \le p < \infty$ are kept because the page states the result under
them; the proof does not use them.

Source: as stated on the repository page `graph/roadmap/MeasureTheory/lp-spaces/`
`duality-of-lp-spaces/lp-order-interval-splitting.md`, which credits [Juha Kinnunen, *Real Analysis*
(§5.1, proof of Theorem 5.2, step (11), p. 121, pointwise-minimum construction in the proof of
additivity)][kinnunen2026real] (not read; unverified). -/
theorem inf_sub_split_of_le_add {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (_hμ : μ.Regular) {p : ℝ≥0∞} (_hp : 1 ≤ p) (_hp' : p ≠ ∞) {f h g : Lp ℝ p μ} (hf : 0 ≤ f)
    (hh : 0 ≤ h) (hg₀ : 0 ≤ g) (hg : g ≤ f + h) :
    g = g ⊓ f + (g - g ⊓ f) ∧ 0 ≤ g ⊓ f ∧ g ⊓ f ≤ f ∧ 0 ≤ g - g ⊓ f ∧ g - g ⊓ f ≤ h := by
  refine ⟨(add_sub_cancel _ _).symm, le_inf hg₀ hf, inf_le_right, sub_nonneg.2 inf_le_left, ?_⟩
  rw [sub_inf, sub_self]
  exact sup_le hh (sub_le_iff_le_add'.2 hg)

end MeasureTheory.Lp
