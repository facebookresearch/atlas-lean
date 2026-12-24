/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.AggregatedBiomassChemostat
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Fast attachment and detachment in the chemostat with aggregated biomass

When attachment and detachment are fast, the planktonic and aggregated biomass of the chemostat
of `Domains.Biology.Dynamics.AggregatedBiomassChemostat` exchange on a short time scale `ε`, and
on bounded time intervals the substrate and the total biomass follow, as `ε → 0⁺`, the reduced
chemostat with density-dependent growth and removal (`aggregatedReducedField`). This file states
that convergence as a target.

## References

* [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (not read;
  unverified)][rapaport2018aggregated]
-/

public section

open Filter Set Topology
open Domains.Biology.Dynamics.AggregatedBiomassChemostat

namespace WantedExt.Biology.AggregatedBiomassChemostatWanted

/-- **Slow-fast reduction of the chemostat with aggregated biomass.** Consider the chemostat with
substrate concentration $s$, planktonic (free) biomass $u$ and aggregated biomass $v$ in which
attachment and detachment act on the fast time scale $\varepsilon > 0$:
$$
\dot s = D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\quad
\dot u = \mu_u(s)\,u - D_u u - \tfrac{1}{\varepsilon}\bigl(\alpha(u, v)\,u - \beta(v)\,v\bigr),\quad
\dot v = \mu_v(s)\,v - D_v v + \tfrac{1}{\varepsilon}\bigl(\alpha(u, v)\,u - \beta(v)\,v\bigr).
$$
Assume that the growth rates $\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ are continuously
differentiable, nondecreasing on $[0, \infty)$, vanish at $0$ and satisfy $\mu_v(s) < \mu_u(s)$ for
$s > 0$; that the dilution rate $D$ and the removal rates satisfy $D \ge D_u \ge D_v > 0$; that the
input substrate concentration $S_{in}$ is positive; and that the specific attachment rate
$\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and the specific detachment rate
$\beta : \mathbb{R} \to \mathbb{R}$ have continuously differentiable fluxes
$(u, v) \mapsto \alpha(u, v)\,u$ and $v \mapsto \beta(v)\,v$ and satisfy, for $u, v \ge 0$:

* $\alpha(u, 0) > 0$ when $u > 0$;
* $u \mapsto \alpha(u, v)$ is strictly increasing and $v \mapsto \alpha(u, v)$ is nondecreasing on
  $[0, \infty)$;
* $\partial\alpha/\partial v\,(u, v) \le \partial\alpha/\partial u\,(u, v)$ when $u, v > 0$;
* $\beta$ is nonincreasing on $[0, \infty)$ and $\beta(v) > 0$ when $v > 0$;
* $v \mapsto \beta(v)\,v$ is nondecreasing on $[0, \infty)$.

Let $\bar p(x)$ be a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise, and put
$\mu(s, x) = \bar p(x)\,\mu_u(s) + (1 - \bar p(x))\,\mu_v(s)$ and
$d(x) = \bar p(x)\,D_u + (1 - \bar p(x))\,D_v$. Fix $T > 0$ and an initial state $(s_0, u_0, v_0)$
with $s_0, u_0, v_0 \ge 0$ and $u_0 + v_0 > 0$. Let $(\bar s, \bar x)$ solve the reduced chemostat
$\dot s = D(S_{in} - s) - \mu(s, x)\,x$, $\dot x = \mu(s, x)\,x - d(x)\,x$ on $[0, T]$ with
$(\bar s(0), \bar x(0)) = (s_0, u_0 + v_0)$, and for every $\varepsilon > 0$ let
$(s_\varepsilon, u_\varepsilon, v_\varepsilon)$ solve the system above on $[0, T]$ from
$(s_0, u_0, v_0)$, all derivatives being taken within $[0, T]$. Then, as $\varepsilon \to 0^+$,
$s_\varepsilon \to \bar s$ and $u_\varepsilon + v_\varepsilon \to \bar x$ uniformly on $[0, T]$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (§4, p. 11, and
§5, (5.1), pp. 14 and 16) (not read; unverified)][rapaport2018aggregated], which states this
convergence, citing Tikhonov's theorem, for $D = D_u = D_v$ (§4) and for the reduced model (5.1)
with $D_v < D_u \le D$ (§5), under its Assumptions 2.1 (p. 4), which allow $D \ge D_u \ge D_v$, with
smooth growth rates and a positive input substrate concentration $S_{in}$ (p. 3); it does not prove
it. The source's "increasing" for $\alpha$ is read here as strictly increasing in $u$ and
nondecreasing in $v$, and the two fluxes, through which alone $\alpha$ and $\beta$ enter the
right-hand side of the full system, are taken continuously differentiable so that this right-hand
side is continuously differentiable and $\bar p$ is continuously differentiable on $(0, \infty)$,
which makes the right-hand side of the reduced chemostat continuously differentiable where $x > 0$.
-/
theorem_wanted tendstoUniformlyOn_aggregatedReduction {μu μv β : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    {D Sin Du Dv T : ℝ} (hμu : ContDiff ℝ 1 μu) (hμv : ContDiff ℝ 1 μv)
    (hμum : MonotoneOn μu (Ici 0)) (hμvm : MonotoneOn μv (Ici 0)) (hμu0 : μu 0 = 0)
    (hμv0 : μv 0 = 0) (hμuv : ∀ s, 0 < s → μv s < μu s) (hDuD : Du ≤ D) (hDvDu : Dv ≤ Du)
    (hDv : 0 < Dv) (hα : ContDiff ℝ 1 fun q : ℝ × ℝ => α q.1 q.2 * q.1)
    (hβ : ContDiff ℝ 1 fun v => β v * v)
    (hα0 : ∀ u, 0 < u → 0 < α u 0) (hαu : ∀ v, 0 ≤ v → StrictMonoOn (fun u => α u v) (Ici 0))
    (hαv : ∀ u, 0 ≤ u → MonotoneOn (α u) (Ici 0))
    (hαuv : ∀ u v, 0 < u → 0 < v → deriv (α u) v ≤ deriv (fun u' => α u' v) u)
    (hβanti : AntitoneOn β (Ici 0)) (hβ0 : ∀ v, 0 < v → 0 < β v)
    (hβv : MonotoneOn (fun v => β v * v) (Ici 0)) (hSin : 0 < Sin) (hT : 0 < T)
    {y₀ : Fin 3 → ℝ} (hy₀ : 0 ≤ y₀) (hx₀ : 0 < y₀ 1 + y₀ 2) {z : ℝ → Fin 2 → ℝ}
    (hz : IsIntegralCurveOn z (fun _ => aggregatedReducedField μu μv α β D Sin Du Dv) (Icc 0 T))
    (hz₀ : z 0 = ![y₀ 0, y₀ 1 + y₀ 2]) {y : ℝ → ℝ → Fin 3 → ℝ}
    (hy : ∀ ε, 0 < ε → IsIntegralCurveOn (y ε)
      (fun _ => aggregatedField μu μv (fun u v => α u v / ε) (fun v => β v / ε) D Sin Du Dv)
      (Icc 0 T))
    (hy₀' : ∀ ε, 0 < ε → y ε 0 = y₀) :
    TendstoUniformlyOn (fun ε t => y ε t 0) (fun t => z t 0) (𝓝[>] 0) (Icc 0 T) ∧
      TendstoUniformlyOn (fun ε t => y ε t 1 + y ε t 2) (fun t => z t 1) (𝓝[>] 0) (Icc 0 T)

end WantedExt.Biology.AggregatedBiomassChemostatWanted
