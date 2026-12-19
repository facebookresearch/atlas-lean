/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Possibly unbounded polydiscs

A possibly unbounded polydisc in $\mathbb{C}^n$ is a set $\Delta_r(w)$ of points whose coordinates
lie within given radii of a centre, where some radii may be infinite: its factors are open discs
and copies of the whole complex plane.

## Main definitions

* `IsPossiblyUnboundedPolydisc`: a set of the form $\Delta_r(w)$ with every radius positive,
  finite or infinite.

## Main statements

* `isPossiblyUnboundedPolydisc_iff`: the sets with this property are the products of open discs
  of positive finite radius and copies of $\mathbb{C}$.

## Implementation notes

The radii are extended nonnegative reals, and the factor in coordinate `j` is Mathlib's
`Metric.eball (w j) (r j)`, which is the whole plane when `r j = ∞`. With finite radii the set is
`Set.univ.pi fun j => Metric.ball (w j) (r j)`. Other modules of
`MathlibExt.SeveralComplexVariables` write closed polydiscs as products of `Metric.closedBall`,
and open polydiscs of equal radii as balls of the sup norm on `Fin n → ℂ`.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (Definition 1.1.1, p. 13; Exercise 1.2.3,
  p. 22; §4.4, p. 141; Lemma 4.4.7, p. 143)][lebl2026scv]
-/

@[expose] public section

open Metric Set
open scoped ENNReal

namespace MathlibExt.SeveralComplexVariables

/-- **A polydisc with permitted whole-plane factors.** Let $n$ be a natural number. For a centre
$w = (w_1, \dots, w_n) \in \mathbb{C}^n$ and radii $r = (r_1, \dots, r_n)$, each positive and
either finite or $\infty$, write
$\Delta_r(w) = \{z \in \mathbb{C}^n : |z_j - w_j| < r_j \text{ for all } j\}$, where
$|z_j - w_j| < \infty$ always holds. Its factor in coordinate $j$ is the open disc of radius
$r_j$ about $w_j$ when $r_j$ is finite, and the entire complex plane $\mathbb{C}$ when
$r_j = \infty$. The possibly unbounded polydiscs in $\mathbb{C}^n$ are the sets $\Delta_r(w)$
for such $w$ and $r$, that is, the Cartesian products $D_1 \times \cdots \times D_n$ in which
each factor is an open disc of positive finite radius or $\mathbb{C}$. When every $r_j$ is
finite, $\Delta_r(w)$ is the polydisc of centre $w$ and polyradius $r$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.1, Definition 1.1.1, p. 13;
Exercise 1.2.3, p. 22; §4.4, the paragraph before Theorem 4.4.5, p. 141; Lemma 4.4.7,
p. 143)][lebl2026scv]. -/
def IsPossiblyUnboundedPolydisc {n : ℕ} (Δ : Set (Fin n → ℂ)) : Prop :=
  ∃ (w : Fin n → ℂ) (r : Fin n → ℝ≥0∞), (∀ j, 0 < r j) ∧ Δ = univ.pi fun j => eball (w j) (r j)

-- A possibly unbounded polydisc is a product of factors, each an open disc of positive finite
-- radius or the whole plane, and every such product is one.
theorem isPossiblyUnboundedPolydisc_iff {n : ℕ} {Δ : Set (Fin n → ℂ)} :
    IsPossiblyUnboundedPolydisc Δ ↔ ∃ D : Fin n → Set ℂ, Δ = univ.pi D ∧
      ∀ j, (∃ (c : ℂ) (ρ : ℝ), 0 < ρ ∧ D j = ball c ρ) ∨ D j = univ := by
  constructor
  · rintro ⟨w, r, hr, rfl⟩
    refine ⟨fun j => eball (w j) (r j), rfl, fun j => ?_⟩
    rcases eq_or_ne (r j) ∞ with h | h
    · exact Or.inr (by simp only [h, eball_top])
    · refine Or.inl ⟨w j, (r j).toReal, ENNReal.toReal_pos (hr j).ne' h, ?_⟩
      simp only [← eball_ofReal, ENNReal.ofReal_toReal h]
  · rintro ⟨D, rfl, hD⟩
    have h : ∀ j, ∃ (c : ℂ) (r : ℝ≥0∞), 0 < r ∧ D j = eball c r := by
      intro j
      rcases hD j with ⟨c, ρ, hρ, hc⟩ | hu
      · exact ⟨c, ENNReal.ofReal ρ, ENNReal.ofReal_pos.2 hρ, by rw [hc, eball_ofReal]⟩
      · exact ⟨0, ∞, ENNReal.zero_lt_top, by rw [hu, eball_top]⟩
    choose w r hr hwr using h
    exact ⟨w, r, hr, by congr 1; funext j; exact hwr j⟩

end MathlibExt.SeveralComplexVariables
