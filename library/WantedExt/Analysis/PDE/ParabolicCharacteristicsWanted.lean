/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import WantedExt.Geometry.WeinsteinConjecture3DWanted

/-!
# Transport along parabolic characteristics

The space and time coordinates of a point in the plane are indexed by `0` and `1`, respectively.
-/

public section

open scoped Manifold
open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry

namespace MetaMathlibExt

/-- **Transport with speed equal to time along parabolic characteristics.** The following
characterisation is attributed to Ivrii. For the equation $u_t + t u_x = 0$ on the whole real
$(x,t)$-plane, the smooth integral curves of the field
$(x,t) \mapsto (t,1)$ parametrised by time, $t \mapsto (x(t),t)$, are exactly the curves with
$x(t) = s + t^2/2$ for some $s \in \mathbb{R}$.

A real-valued function $u$ on the plane is a $C^1$ solution if and only if
$u(x,t) = F(x-t^2/2)$ for some $F \in C^1(\mathbb{R},\mathbb{R})$. For each
$f \in C^1(\mathbb{R},\mathbb{R})$, the unique $C^1$ solution satisfying $u(x,0) = f(x)$ for
all real $x$ is $u(x,t) = f(x-t^2/2)$.

Source: [Victor Ivrii, *Partial Differential Equations* (§2.1.1, (2.1.1)–(2.1.2), printed p. 27,
and §2.1.3, Example 2.1.1, p. 28; final comparison of initial lines in Example 2.1.2,
p. 29)][ivrii2021pde] (not read; unverified). -/
theorem_wanted transport_along_parabolic_characteristics :
    let solves (u : (Fin 2 → ℝ) → ℝ) :=
      ContDiffOn ℝ 1 u Set.univ ∧ ∀ p, partialDeriv u 1 p + p 1 * partialDeriv u 0 p = 0
    let transport (f : ℝ → ℝ) (p : Fin 2 → ℝ) := f (p 0 - p 1 ^ 2 / 2)
    (∀ x : ℝ → ℝ,
      WeinsteinConjecture3DProblem.IsIntegralCurve 𝓘(ℝ, Fin 2 → ℝ)
        (fun p : Fin 2 → ℝ ↦ ![p 1, 1]) (fun t ↦ ![x t, t]) ↔
      ∃ s : ℝ, ∀ t : ℝ, x t = s + t ^ 2 / 2) ∧
    (∀ u, solves u ↔ ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F Set.univ ∧ u = transport F) ∧
    ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f Set.univ →
      ∀ u, (solves u ∧ ∀ x : ℝ, u ![x, 0] = f x) ↔ u = transport f

end MetaMathlibExt
