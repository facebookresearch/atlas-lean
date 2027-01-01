/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.ODE.PlanarFlowStability

/-!
# Symmetric dispersal between two logistic patches

The target combines the dynamics at the origin and at coexistence with the sharp bound on
the total population along the continued equilibrium curve.
-/

public section

namespace WantedExt.Biology.TwoPatchLogistic

open Filter Set MathlibExt.Analysis.ODE.PlanarFlowStability
open scoped Topology

/-- **Maximal total population and origin instability in the two-patch logistic model.**
The ATLAS page gives the following formulation of the claims of Jorba-Cuscó et al.
Let $r,k>0$. For each $D\ge 0$ consider the system

$$\dot x=x(1-x)+D(y-x),\qquad \dot y=ry(1-y/k)+D(x-y).$$

There are no nonconstant periodic orbits. A coexistence equilibrium $P(D)$ is globally
asymptotically stable in the open first quadrant. Count connections by the images of entire
planar solutions tending to the origin at $-\infty$ and to $P(D)$ at $+\infty$.
For $D<r/(1+r)$ the origin repels (it is asymptotically stable in reverse time on some
neighbourhood) and there are infinitely many connections. For $D>r/(1+r)$ it is a hyperbolic
saddle with just one connection, in the open first quadrant.

Write $\Omega(D)$ for the sum of the coordinates of $P(D)$. For $k=1$, $P(D)=(1,1)$.
For $k\ne 1$, the page takes the upper bound

$$\Omega^*=\tfrac12\left(\sqrt{1+((r^2+1)/r)k+k^2}+1+k\right)$$

as the supremum of the totals of positive equilibria over **real** $D$, not necessarily a
maximum for $D\ge 0$. It is attained for some real $D$ exactly when $k\ne r(3+r)/(1+3r)$;
at equality $\Omega(D)\to\Omega^*$ as $D\to+\infty$. The page's example $r=2$, $k=1/2$
has $\Omega$ strictly decreasing from $3/2$ on $[0,\infty)$, always below the bound.

Source: [M. Jorba-Cuscó, R. I. Oliva-Zúniga, J. Sardanyés and D. Pérez-Palau,
*Optimal dispersal and diffusion-enhanced robustness in two-patch metapopulations:
origin’s saddle-source nature matters* (§§2 and 4, Theorems 2.4 and 4.4, Remark 5 and
Corollary 4.5, numbering of arXiv:2308.01364)][jorbaCusco2024dispersal] (not read; unverified). -/
theorem_wanted origin_and_maximal_total (r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    let field (D : ℝ) (z : ℝ × ℝ) :=
      (z.1 * (1 - z.1) + D * (z.2 - z.1), r * z.2 * (1 - z.2 / k) + D * (z.1 - z.2))
    let Q := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    let total (z : ℝ × ℝ) := z.1 + z.2
    ∃ P : ℝ → ℝ × ℝ,
      let Ω := total ∘ P
      (∀ D ≥ 0,
        let connections : Set (Set (ℝ × ℝ)) :=
          {s | ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurve γ (fun _ => field D) ∧
            Tendsto γ atBot (𝓝 0) ∧ Tendsto γ atTop (𝓝 (P D)) ∧ range γ = s}
        (¬ ∃ γ, IsPeriodicOrbit (field D) univ γ) ∧
        IsGloballyAsymptoticallyStable (field D) Q (P D) ∧
        (D < r / (1 + r) →
          (∃ U ∈ 𝓝 (0 : ℝ × ℝ), IsGlobalRepellor (field D) U 0) ∧ connections.Infinite) ∧
        (r / (1 + r) < D → IsSaddle (field D) 0 ∧ ∃ s, connections = {s} ∧ s ⊆ Q)) ∧
      (k = 1 → ∀ D ≥ 0, P D = (1, 1)) ∧
      (k ≠ 1 →
        let bound := (Real.sqrt (1 + (r ^ 2 + 1) / r * k + k ^ 2) + (1 + k)) / 2
        let critical := r * (3 + r) / (1 + 3 * r)
        let totals := {s : ℝ | ∃ D : ℝ, ∃ z ∈ Q, field D z = 0 ∧ total z = s}
        (∀ D ≥ 0, Ω D ≤ bound) ∧ IsLUB totals bound ∧ (bound ∈ totals ↔ k ≠ critical) ∧
        (k = critical → Tendsto Ω atTop (𝓝 bound)) ∧
        (r = 2 → k = 1 / 2 → Ω 0 = 3 / 2 ∧ StrictAntiOn Ω (Ici 0) ∧ ∀ D ≥ 0, Ω D < bound))

end WantedExt.Biology.TwoPatchLogistic
