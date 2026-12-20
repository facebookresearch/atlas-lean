/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex

namespace Cslib.MachineLearning

/-- Online convex optimization and projected online gradient descent.

For a set `K` in a real inner product space `E`, a map `proj : E → K` satisfying
`‖proj y - z‖ ≤ ‖y - z‖` for every `y : E` and `z : K`,
positive step sizes, and a feasible initial point, construct a learner, its round payments,
and its regret against feasible comparators. At round `t` the learner receives only the
`t` previously revealed loss/subgradient pairs, so it plays before the current loss is
revealed. Each revealed loss is convex on the feasible set and its subgradient inequality
holds for all feasible points. The learner starts at `x0`, follows the projected-gradient
update, and agrees with `ogdIterVarying`. Its payment is the current loss at its play, and
its regret after `T` rounds is the sum of loss differences against the comparator.

Sources: Martin Zinkevich, "Online Convex Programming and Generalized Infinitesimal
Gradient Ascent", ICML, 2003; Elad Hazan, *Introduction to Online Convex Optimization*,
MIT Press, 2022. -/
public def_wanted projected_online_gradient_descent_protocol
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (proj : E → K)
    (hproj : ∀ (y : E) (z : K), ‖(proj y : E) - (z : E)‖ ≤ ‖y - (z : E)‖)
    (η : ℕ → ℝ) (hη : ∀ t, 0 < η t) (x0 : K) :
    Σ' (play : ∀ t : ℕ, (Fin t → (E → ℝ) × (E → E)) → K)
      (paid : (ℕ → E → ℝ) → (ℕ → E → E) → ℕ → ℝ)
      (regret : (ℕ → E → ℝ) → (ℕ → E → E) → K → ℕ → ℝ),
      ∀ (f : ℕ → E → ℝ) (g : ℕ → E → E),
        (∀ t, ConvexOn ℝ K (f t)) →
        (∀ (t : ℕ) (x : E), x ∈ K → ∀ (y : E), y ∈ K →
          f t x + ⟪g t x, y - x⟫_ℝ ≤ f t y) →
        let x : ℕ → K := fun t => play t (fun s : Fin t => (f s.val, g s.val))
        x 0 = x0 ∧
        (∀ t, x (t + 1) = proj ((x t : E) - η t • g t (x t : E))) ∧
        (∀ t, (x t : E) = ogdIterVarying (fun y => (proj y : E)) g η (x0 : E) t) ∧
        (∀ t, paid f g t = f t (x t : E)) ∧
        (∀ (u : K) (T : ℕ), regret f g u T =
          ∑ t ∈ Finset.range T, (f t (x t : E) - f t (u : E)))

end Cslib.MachineLearning
