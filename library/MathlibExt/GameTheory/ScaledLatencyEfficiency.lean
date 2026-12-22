/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset

variable {E C P : Type*}

/-- **A uniform speed increase on a routing network.** Keep each commodity and the edges of
its routes unchanged. At speed $s$, replace an edge latency $c(x)$ by $c(x/s)/s$.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.4, Theorem 6.4.14, p. 184, for the upgrade at speed two; the parameterized
network is defined here. -/
noncomputable def atSpeed (N : RoutingInstance E C P) (s : ℝ) : RoutingInstance E C P :=
  { N with latency := fun e x => N.latency e (x / s) / s }

variable [Fintype P] [DecidableEq E] (N : RoutingInstance E C P)

private theorem edge_load_div (s : ℝ) (f : P → ℝ) (e : E) :
    N.edgeFlow (fun p => f p / s) e = N.edgeFlow f e / s := by
  simp only [edgeFlow, sum_div]

private theorem route_time_div (s : ℝ) (f : P → ℝ) (p : P) :
    (N.atSpeed s).pathLatency f p = N.pathLatency (fun q => f q / s) p / s := by
  rw [pathLatency, pathLatency, sum_div]; apply sum_congr rfl; intro e _
  change N.latency e (N.edgeFlow f e / s) / s = _
  rw [edge_load_div]

variable [DecidableEq C]

/-- **Equilibrium and cost under rescaling.** A feasible Wardrop flow in the faster network
corresponds, by dividing every path flow by $s>0$, to a feasible Wardrop flow on the original
network with every commodity's demand divided by $s$. The two total costs coincide.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.4, Theorem 6.4.14, p. 184, for the speed-two change of latency;
the equivalence and cost identity for arbitrary positive speed are proved here. -/
theorem atSpeed_flow_iff [Fintype E] {s : ℝ} (hs : 0 < s) (r : C → ℝ) (f : P → ℝ) :
    (((N.atSpeed s).IsFeasible r f ∧ (N.atSpeed s).IsWardrop f) ↔
      N.IsFeasible (fun i => r i / s) (fun p => f p / s) ∧
        N.IsWardrop (fun p => f p / s)) ∧
    (N.atSpeed s).cost f = N.cost (fun p => f p / s) := by
  have hf : (N.atSpeed s).IsFeasible r f ↔
      N.IsFeasible (fun i => r i / s) (fun p => f p / s) := by
    change ((∀ p, 0 ≤ f p) ∧ _) ↔ ((∀ p, 0 ≤ f p / s) ∧ _)
    apply and_congr
    · exact forall_congr' fun p => by rw [le_div_iff₀ hs, zero_mul]
    · apply forall_congr'; intro i
      rw [← sum_div]; exact (div_left_inj₀ hs.ne').symm
  have hw : (N.atSpeed s).IsWardrop f ↔ N.IsWardrop (fun p => f p / s) := by
    constructor
    · intro hw p q hc hp
      have h := hw p q hc ((div_pos_iff_of_pos_right hs).mp hp)
      rw [route_time_div, route_time_div, div_le_div_iff_of_pos_right hs] at h; exact h
    · intro hw p q hc hp; rw [route_time_div, route_time_div, div_le_div_iff_of_pos_right hs]
      exact hw p q hc (div_pos hp hs)
  refine ⟨and_congr hf hw, sum_congr rfl fun e _ => ?_⟩
  change N.latency e (N.edgeFlow f e / s) / s * N.edgeFlow f e = _
  rw [edge_load_div]; ring

/-- **Efficiency of a uniformly upgraded road network.** In a network with finitely many roads
and commodities, fix the commodity demands and edge latencies nonnegative and nondecreasing on
nonnegative loads. At speed $s>1$, a Wardrop flow's
cost multiplied by $s-1$ is at most the cost of every feasible routing in the original network.
In particular, at speed two its equilibrium cost is no greater than the original optimum.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.4, Theorem 6.4.14, p. 184, for doubled speed and optimal routing;
the bound for general speed and arbitrary feasible comparisons is proved here. -/
theorem atSpeed_equilibrium_cost_le [Fintype E] [Finite C] {s : ℝ} (hs : 1 < s)
    (hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0))
    (hnn : ∀ e x, 0 ≤ x → 0 ≤ N.latency e x) {r : C → ℝ} {f g : P → ℝ}
    (hf : (N.atSpeed s).IsFeasible r f) (hw : (N.atSpeed s).IsWardrop f)
    (hg : N.IsFeasible r g) : (s - 1) * (N.atSpeed s).cost f ≤ N.cost g := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨bridge, costEq⟩ := N.atSpeed_flow_iff hs0 r f
  obtain ⟨feas, wardrop⟩ := bridge.mp ⟨hf, hw⟩
  rw [costEq]
  apply wardrop.mul_cost_le_of_feasible_one_add hmono hnn feas
  convert hg using 1
  funext i; change (1 + (s - 1)) * (r i / s) = r i
  field_simp; ring

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
