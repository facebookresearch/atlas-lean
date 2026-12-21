/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.EliteDominatedCollapse

/-!
# Population collapse in the Elite-dominated HANDY model

The generic system, the hypotheses H and H$^*$, the Elite-dominated HANDY model and its
parameters, and the proofs of items 1–3 of the page (no coexistence equilibrium, every H
trajectory is an H$^*$ trajectory, collapse along every H$^*$ trajectory) are in
`Domains.Biology.PopulationDynamics.EliteDominatedCollapse`, which also proves the hypotheses
$H_3$ and $H^*_2$ along a trajectory of the model at the times with nonnegative stored food and
$C, E > 0$ (`handy_elite_shortage`). The statement below is item 4: the trajectories of the
Elite-dominated HANDY model whose two food stocks are nonnegative at time $0$, with
$B(0), C(0), E(0) > 0$, are H$^*$ trajectories, so they collapse.
-/

public section

namespace WantedExt.Biology.EliteDominatedCollapseWanted

open Domains.Biology.PopulationDynamics.EliteDominatedCollapse
open Filter
open scoped Topology

/-- **Collapse in the Elite-dominated HANDY model.** The repository page states that every
trajectory of the Elite-dominated HANDY model, with constant or time-dependent parameters, with
$B(0), C(0), E(0) > 0$, where $B = B_{\mathrm{Env}} + B_{\mathrm{Stor}}$, gives an H$^*$
trajectory $(B, C, E)$, and hence $C(t) \to 0$ and $E(t) \to 0$ as $t \to \infty$.

Here the model is $B_{\mathrm{Env}}' = \gamma B_{\mathrm{Env}}(1 - B_{\mathrm{Env}}/\lambda) - \nu
B_{\mathrm{Env}} C$, $B_{\mathrm{Stor}}' = \nu B_{\mathrm{Env}} C - \sigma (C + \kappa E)\min\{1,
Z\} - \varepsilon B_{\mathrm{Stor}}$, $C' = G(Z)\,C$, $E' = G(\kappa Z)\,E$, with
$Z = (B_{\mathrm{Stor}}/\rho)/(C + \kappa E)$ and $G(z) = \xi_1 + (\xi_2 - \xi_1)\min\{1, z\}$; the
constants are $\sigma > 0$ and $\xi_1 < 0 < \xi_2$, and $\lambda, \gamma, \varepsilon, \rho, \nu,
\kappa$ are bounded $C^1$ functions of the time with bounded derivatives, with
$\inf\lambda, \inf\gamma, \inf\varepsilon, \inf\rho, \inf\nu > 0$ and $\inf\kappa > 1$ (constant
parameters are constant functions). A trajectory is a function
$x(t) = (B_{\mathrm{Env}}(t), B_{\mathrm{Stor}}(t), C(t), E(t))$ whose derivative at every time
$t \ge 0$ is the right-hand side of the model, and the statement reads the two food stocks as
nonnegative at time $0$.

Source: as stated on the repository page [Population collapse in Elite-dominated HANDY-type
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/qualitative-models-of-societal-collapse/population-collapse-in-elite-dominated-handy-type-models.md),
which credits [Naghmeh Akhavan, James A. Yorke, *Population collapse in Elite-dominated
societies: A differential equations model without differential equations* (Section 2 (H model,
hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3,
Propositions 4–5, Theorem 6 and Proposition 8)][akhavan2019population] (not read; unverified). -/
theorem_wanted handy_isHStarTrajectory (P : HandyParams) (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (handyField P t (x t)) t)
    (hEnv : 0 ≤ x 0 0) (hStor : 0 ≤ x 0 1) (hB : 0 < x 0 0 + x 0 1) (hC : 0 < x 0 2)
    (hE : 0 < x 0 3) :
    IsHStarTrajectory (fun t => ![x t 0 + x t 1, x t 2, x t 3]) ∧
      Tendsto (fun t => x t 2) atTop (𝓝 0) ∧ Tendsto (fun t => x t 3) atTop (𝓝 0)

end WantedExt.Biology.EliteDominatedCollapseWanted
