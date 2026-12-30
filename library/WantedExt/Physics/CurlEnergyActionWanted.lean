/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.PDE.ScalarConservationLaw
public import PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Curl-energy action for a spatial vector potential

Stationarity of the action with a spatial curl-energy term is equivalent to the
second-order curl-curl equation in the interior of a spacetime box.
-/

open MeasureTheory
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)
open PhyslibExt.Electromagnetism.SeparableVacuumMaxwell (spaceCurl)

namespace WantedExt.Physics.CurlEnergyActionWanted

/-- **Curl-energy action for a spatial vector potential.** Let $I \subset \mathbb{R}$ be open and
bounded, let $\Omega \subset \mathbb{R}^3$ be open and bounded, let $c > 0$, and let $u$ be a
smooth three-component real field on the closure of the spacetime box. Write the action
$S[u] = \frac{1}{2} \int_I \int_\Omega (|\partial_t u|^2 - c^2 |\nabla \times u|^2) \,dx\,dt$.
Then $u$ is stationary under every smooth three-component variation supported in the interior of
the box if and only if $\partial_t^2 u + c^2 \nabla \times (\nabla \times u) = 0$ at every interior
point. Spacetime is four-dimensional Euclidean space with time as the first coordinate; the curl
is the coordinate curl from one-variable derivatives.

Source: Victor Ivrii, *Partial Differential Equations*, §10.5.2, Example 10.5.5, printed p. 322,
(10.5.33)–(10.5.34),
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=332. -/
public theorem_wanted curlEnergyAction_stationary_iff
    (I : Set ℝ) (Ω : Set (E 3)) (u : E 4 → Fin 3 → ℝ) (c : ℝ)
    (hc : 0 < c) (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hbI : Bornology.IsBounded I) (hbΩ : Bornology.IsBounded Ω)
    (hu : ContDiffOn ℝ ∞ u
      (closure {p : E 4 | p 0 ∈ I ∧ (WithLp.toLp 2 (fun i : Fin 3 => p i.succ)) ∈ Ω})) :
    let e3 : ℝ → ℝ → ℝ → E 3 := fun x y z => WithLp.toLp 2 ![x, y, z]
    let uncurried : (E 4 → Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → Fin 3 → ℝ :=
      fun w t x y z => w (spacetimePoint (e3 x y z) t)
    let kinetic : (E 4 → Fin 3 → ℝ) → ℝ → E 3 → ℝ := fun w t x =>
      ∑ i : Fin 3, (deriv (fun s : ℝ => w (spacetimePoint x s) i) t) ^ 2
    let potential : (E 4 → Fin 3 → ℝ) → ℝ → E 3 → ℝ := fun w t x =>
      ∑ i : Fin 3, (spaceCurl (uncurried w) t (x 0) (x 1) (x 2) i) ^ 2
    let action : (E 4 → Fin 3 → ℝ) → ℝ := fun w =>
      (1 / 2) * ∫ t in I, ∫ x in Ω, (kinetic w t x - c ^ 2 * potential w t x)
    let box : Set (E 4) :=
      {p : E 4 | p 0 ∈ I ∧ (WithLp.toLp 2 (fun i : Fin 3 => p i.succ)) ∈ Ω}
    ((∀ v : E 4 → Fin 3 → ℝ,
        (∀ i, IsTestFunctionOn (interior box) (fun p => v p i)) →
        HasDerivAt (fun ε : ℝ => action (fun p => u p + ε • v p)) 0 0) ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        (fun i : Fin 3 =>
            deriv (fun s : ℝ => deriv (fun s : ℝ => u (spacetimePoint x s) i) s) t) +
          c ^ 2 • spaceCurl (fun t x y z => spaceCurl (uncurried u) t x y z) t (x 0)
            (x 1) (x 2) = 0)

end WantedExt.Physics.CurlEnergyActionWanted
