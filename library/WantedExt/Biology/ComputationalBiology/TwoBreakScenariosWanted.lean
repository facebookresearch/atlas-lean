/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TwoBreakScenarios

/-!
# Minimum-cost parsimonious 2-break scenarios

The statement uses the model of `Domains.Biology.ComputationalBiology.TwoBreakScenarios`: an
Eulerian 2-edge-coloured multigraph `G` with `e(G)` black edges (`TwoColouredGraph.numEdges`)
and the number `c(G)` of cycles of a maximum alternating cycle decomposition (`maxCycles`).

The least length of a 2-break scenario for `G` is `e(G) - c(G)`, and a parsimonious scenario
splits along a maximum alternating cycle decomposition: its 2-breaks can be shared out among the
cycles of such a decomposition so that those of each cycle, in order, form a scenario for it.
For a cost function on 2-breaks that takes no negative value on them, the least cost of a
parsimonious scenario is the least sum, over the maximum alternating cycle decompositions, of the
least costs of parsimonious scenarios for their cycles; and for a simple cycle it is the least
such cost over its Eulerian circles (`circle`), a 2-break of a circle costing what its image in
the cycle costs. The problem thus reduces to circles, in which every vertex meets one black and one
gray edge.

The source's cost results for its vertex-coloured cost function (Sections 4 and 5) are not part
of this statement.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TwoBreakScenariosWanted

open Domains.Biology.ComputationalBiology.TwoBreakScenarios
open Domains.Biology.ComputationalBiology.TwoBreakScenarios.TwoColouredGraph

/-- **Minimum-cost parsimonious 2-break scenarios.** Let $G$ be an Eulerian 2-edge-coloured
multigraph, with $e(G)$ black edges, and let $c(G)$ be the number of cycles of a maximum
alternating cycle decomposition of $G$.

1. The least length of a 2-break scenario for $G$ is $e(G) - c(G)$. Every parsimonious scenario
   splits along a maximum alternating cycle decomposition of $G$: its 2-breaks can be assigned
   to the cycles of such a decomposition so that the 2-breaks assigned to each cycle, in their
   order, form a scenario for that cycle.
2. Let $\varphi$ be a cost function on exchanges of edges that is non-negative on 2-breaks, and
   write $\mathrm{MCPS}_\varphi(H)$ for the least cost of a parsimonious scenario for $H$. Then
   $\mathrm{MCPS}_\varphi(G)$ is the least value of $\sum_{c \in C} \mathrm{MCPS}_\varphi(c)$ over
   the maximum alternating cycle decompositions $C$ of $G$.
3. Let $S$ be a simple cycle: an Eulerian 2-edge-coloured multigraph with $c(S) = 1$, and write
   $e = e(S)$. An alternating Eulerian circuit of $S$ is a sequence $w_0, \dots, w_{2e-1}$ of
   vertices whose steps $\{w_{2k}, w_{2k+1}\}$, $k < e$, are exactly the black edges of $S$ and
   whose steps $\{w_{2k+1}, w_{2k+2}\}$, indices modulo $2e$, are exactly its gray edges, with
   multiplicity. The circle on the positions $u_0, \dots, u_{2e-1}$ has the black edges
   $\{u_{2k}, u_{2k+1}\}$ and the gray edges $\{u_{2k+1}, u_{2k+2}\}$, indices modulo $2e$. Then
   $\mathrm{MCPS}_\varphi(S)$ is the least value of $\mathrm{MCPS}_{\varphi_w}$ of the circle over
   the alternating Eulerian circuits $w$ of $S$, where $\varphi_w$ is the cost of the image of an
   exchange under $u_i \mapsto w_i$.

Source: [P. Simonaitis, A. Chateau and K. M. Swenson, *A framework for cost-constrained genome
rearrangement under Double Cut and Join* (Theorem 1 and Corollary 1, Section 2.2; Theorem 2,
Section 3; Theorem 3, Section 3.1, proved in the Appendix)][simonaitis2018framework]. -/
public theorem_wanted twoBreak_parsimonious_length_and_cost {V : Type*} [DecidableEq V] :
    (∀ G : TwoColouredGraph V, G.IsEulerian →
      IsLeast {n | ∃ ρ, IsScenario G ρ ∧ ρ.length = n} (G.numEdges - maxCycles G) ∧
        ∀ ρ, IsParsimonious G ρ → ∃ D, IsMaxCycleDecomposition G D ∧ SplitsAlong ρ D) ∧
    ∀ φ : Exchange V → ℝ, (∀ m, IsTwoBreak m → 0 ≤ φ m) →
      (∀ G : TwoColouredGraph V, G.IsEulerian →
        IsLeast ((fun D => (D.map (mcpsCost φ)).sum) '' {D | IsMaxCycleDecomposition G D})
          (mcpsCost φ G)) ∧
      ∀ S : TwoColouredGraph V, IsSimpleCycle S →
        IsLeast ((fun w => mcpsCost (fun m => φ (mapExchange w m)) (circle S.numEdges)) ''
          {w | IsAlternatingEulerCircuit S w}) (mcpsCost φ S)

end WantedExt.Biology.ComputationalBiology.TwoBreakScenariosWanted
