/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Green identity for the wave operator on the space-time quadrant

The integration-by-parts identity for the one-dimensional wave operator on the quadrant
`{x > 0, t > 0}`, with boundary terms on both faces and no vanishing condition on the faces.
-/

public section

namespace WantedExt.Analysis.WaveGreenIdentityQuadrantWanted

open MeasureTheory
open scoped ContDiff
open MetaMathlibExt (partialDeriv)

/-- **Green identity for waves on the space-time quadrant.** Write points of the plane as
$(x, t)$, let $Q = \{(x, t) : x > 0,\ t > 0\}$, with closure
$\overline{Q} = \{(x, t) : x \ge 0,\ t \ge 0\}$, and let $L = \partial_t^2 - \partial_x^2$. Let
$u, v : \mathbb{R}^2 \to \mathbb{R}$ be smooth ($C^\infty$) on $\overline{Q}$, with derivatives
taken within $\overline{Q}$, so smooth up to both faces and their common corner, and suppose that
$v$ vanishes at every point of $\overline{Q}$ outside some bounded set. Then
$$\int_Q (Lu)\,v\,dx\,dt = \int_Q u\,(Lv)\,dx\,dt
  + \int_0^\infty \big(-u_t v + u v_t\big)(x, 0)\,dx
  + \int_0^\infty \big(u_x v - u v_x\big)(0, t)\,dt.$$
Inside $Q$ the derivatives are the ordinary partial derivatives. On the faces, $u_t(x, 0)$ and
$u_x(0, t)$ (and likewise for $v$) are the one-sided derivatives from inside $\overline{Q}$, in
the direction of increasing $t$ and of increasing $x$ respectively. They are not outward normal
derivatives. Neither function has to vanish on either face, and $u$ need not be bounded. Only the
values of $u$ and $v$ on $\overline{Q}$ enter. The integrals are Lebesgue integrals with respect
to Lebesgue measure.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346 textbook,
snapshot of 7 June 2021, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf,
§11.4.3, Example 11.4.4, (11.4.9)–(11.4.11) and the first integral identity on p. 348. -/
theorem_wanted wave_green_identity_quadrant (u v : (Fin 2 → ℝ) → ℝ)
    (hu : ContDiffOn ℝ ∞ u {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1})
    (hv : ContDiffOn ℝ ∞ v {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1})
    (hv_bdd : Bornology.IsBounded
      ({p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1} ∩ Function.support v)) :
    (∫ p in {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1},
        (partialDeriv (partialDeriv u 1) 1 p - partialDeriv (partialDeriv u 0) 0 p) * v p) =
      (∫ p in {p : Fin 2 → ℝ | 0 < p 0 ∧ 0 < p 1},
          u p * (partialDeriv (partialDeriv v 1) 1 p - partialDeriv (partialDeriv v 0) 0 p)) +
        (∫ x in Set.Ioi (0 : ℝ),
          (-(derivWithin (fun s : ℝ => u ![x, s]) (Set.Ici 0) 0) * v ![x, 0] +
            u ![x, 0] * derivWithin (fun s : ℝ => v ![x, s]) (Set.Ici 0) 0)) +
        (∫ t in Set.Ioi (0 : ℝ),
          (derivWithin (fun s : ℝ => u ![s, t]) (Set.Ici 0) 0 * v ![0, t] -
            u ![0, t] * derivWithin (fun s : ℝ => v ![s, t]) (Set.Ici 0) 0))

end WantedExt.Analysis.WaveGreenIdentityQuadrantWanted
