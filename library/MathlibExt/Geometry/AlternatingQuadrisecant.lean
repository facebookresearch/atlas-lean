/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Alternating visits to a line

A line has alternating visits along a closed curve $\gamma : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$
when it contains four points $a, b, c, d$ in this order along the line that the curve meets, over
one period, first at $a$, then at $c$, then at $b$ and then at $d$. For an injective curve, a knot,
such a line is an alternating quadrisecant.

## Main definitions

* `MathlibExt.Geometry.AlternatingQuadrisecant.HasAlternatingVisits`: a line has alternating
  visits along a closed curve.
* `MathlibExt.Geometry.AlternatingQuadrisecant.IsAlternatingQuadrisecant`: alternating
  quadrisecants of an injective closed curve.

## Implementation notes

The circle $\mathbb{R}/\mathbb{Z}$ is `AddCircle (1 : ℝ)`, and $t \mapsto \gamma(t \bmod 1)$ is
the composite of `γ` with the projection `ℝ → AddCircle (1 : ℝ)`. A line is an affine subspace
of `EuclideanSpace ℝ (Fin 3)` whose direction has dimension one, and four points lie on it in the
order $a, b, c, d$ when $b$ lies strictly between $a$ and $c$ and $c$ strictly between $b$ and
$d$ (`Sbtw`).

## References

* [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and surfaces*
  (§4C, Exercise 4.7, p. 44, and the remark after its semisolution, p. 190)][petrunin2025curves].
-/

public section

namespace MathlibExt.Geometry.AlternatingQuadrisecant

/-- **Alternating visits to a line.** For a continuous closed curve
$\gamma : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$, an affine subspace $L$ of $\mathbb{R}^3$ has
alternating visits along $\gamma$ when $L$ is a line and contains four points $a, b, c, d$ in this
order along $L$ ($b$ strictly between $a$ and $c$, and $c$ strictly between $b$ and $d$), and
there are real numbers $t_1 < t_2 < t_3 < t_4 < t_1 + 1$ whose images under
$t \mapsto \gamma(t \bmod 1)$ are $a, c, b, d$ respectively.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and surfaces*
(§4C, Exercise 4.7, p. 44)][petrunin2025curves], for four common points of a closed curve and a
line, ordered $a, b, c, d$ along the line and $a, c, b, d$ along the curve; the form with
parameters $t_1 < t_2 < t_3 < t_4 < t_1 + 1$ is as on the ATLAS roadmap page *Alternating visits
to a line*. -/
def HasAlternatingVisits (γ : C(AddCircle (1 : ℝ), EuclideanSpace ℝ (Fin 3)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧
    ∃ a b c d : EuclideanSpace ℝ (Fin 3), a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L ∧
      Sbtw ℝ a b c ∧ Sbtw ℝ b c d ∧
      ∃ t₁ t₂ t₃ t₄ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + 1 ∧
        γ t₁ = a ∧ γ t₂ = c ∧ γ t₃ = b ∧ γ t₄ = d

/-- **Alternating quadrisecant.** An affine subspace $L$ of $\mathbb{R}^3$ is an alternating
quadrisecant of a continuous closed curve $\gamma : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$ when
$\gamma$ is injective, so that it parametrizes a knot, and $L$ has alternating visits along
$\gamma$.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and surfaces*
(the remark after the semisolution of Exercise 4.7, p. 190)][petrunin2025curves]; the
injectivity condition is as on the ATLAS roadmap page *Alternating visits to a line*. -/
def IsAlternatingQuadrisecant (γ : C(AddCircle (1 : ℝ), EuclideanSpace ℝ (Fin 3)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Function.Injective γ ∧ HasAlternatingVisits γ L

/-- Alternating visits, unfolded: `L` is a line containing four points `a, b, c, d` in this order
that the curve meets at parameters `t₁ < t₂ < t₃ < t₄ < t₁ + 1`, at `a`, `c`, `b` and `d`
respectively. -/
theorem hasAlternatingVisits_iff (γ : C(AddCircle (1 : ℝ), EuclideanSpace ℝ (Fin 3)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    HasAlternatingVisits γ L ↔ Module.finrank ℝ L.direction = 1 ∧
      ∃ a b c d : EuclideanSpace ℝ (Fin 3), a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L ∧
        Sbtw ℝ a b c ∧ Sbtw ℝ b c d ∧
        ∃ t₁ t₂ t₃ t₄ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + 1 ∧
          γ t₁ = a ∧ γ t₂ = c ∧ γ t₃ = b ∧ γ t₄ = d := by
  rw [HasAlternatingVisits]

/-- A line is an alternating quadrisecant of `γ` exactly when `γ` is injective and the line has
alternating visits along `γ`. -/
theorem isAlternatingQuadrisecant_iff (γ : C(AddCircle (1 : ℝ), EuclideanSpace ℝ (Fin 3)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsAlternatingQuadrisecant γ L ↔ Function.Injective γ ∧ HasAlternatingVisits γ L := by
  rw [IsAlternatingQuadrisecant]

end MathlibExt.Geometry.AlternatingQuadrisecant
