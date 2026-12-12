/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EffectiveResistanceModulus
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The epidemic quasimetric of a graph

For a finite connected graph `G` with graph distance `d_G`, the epidemic quasimetric between `x`
and `y` is the number of contacts exposed when an epidemic started at one of them spreads until it
reaches the other, summed over the two directions, so that an edge exposed in both directions
counts twice: with `Ω(x, r)` the subgraph induced by the ball `{v | d_G(x, v) ≤ r}` and
`|Ω(x, r)|` its number of edges,
`ε(x, y) = |Ω(x, d_G(x, y))| + |Ω(y, d_G(x, y))|`.
The *discrepancy* `δ(a, b) = R_eff(a, b) ε(a, b) / d_G(a, b)²` compares it with the effective
resistance (`SimpleGraph.effectiveResistance`).

The definitions are those of the source for a connected graph. The balls use the extended
distance `SimpleGraph.edist`, which is `⊤` between vertices of different components, so that a
ball contains only vertices reachable from its centre; `SimpleGraph.dist` is `0` between vertices
of different components, so for such vertices `ε(x, y)` counts no edge and `δ(x, y) = 0`; and
`δ(a, a) = 0` by the convention `x / 0 = 0`.

## Main definitions

* `ballEdgeCount G x r`: the number of edges of `G` with both ends in the ball of radius `r` about
  `x`, `|Ω(x, r)|`;
* `epidemicDist G x y`: the epidemic quasimetric `ε(x, y)`;
* `discrepancy G a b`: `R_eff(a, b) ε(a, b) / d_G(a, b)²`;
* `completeWithPendant n`: the complete graph on `n + 1` vertices with a pendant vertex attached to
  one of them.

## Main results

* `epidemicDist_comm`: `ε` is symmetric;
* `epidemicDist_pos`: `ε(x, y) > 0` for distinct vertices in the same component.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the Epidemic
  quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97 (arXiv:1210.1460),
  Sections 3 and 7; section and example numbers follow arXiv:1210.1460.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.EpidemicQuasimetric

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **The size of a ball.** `ballEdgeCount G x r = |Ω(x, r)|`: the number of edges of the subgraph
of `G` induced by the vertices at graph distance at most `r` from `x` (the vertices of other
components are at distance `⊤` and are excluded).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def ballEdgeCount (x : V) (r : ℕ) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, G.edist x v ≤ r).card

/-- A ball contains no edge when every edge has an end farther than `r` from the centre. -/
theorem ballEdgeCount_eq_zero {x : V} {r : ℕ}
    (h : ∀ e ∈ G.edgeSet, ∃ v ∈ e, (r : ℕ∞) < G.edist x v) : ballEdgeCount G x r = 0 := by
  unfold ballEdgeCount
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hall => ?_)
  obtain ⟨v, hv, hlt⟩ := h e (SimpleGraph.mem_edgeFinset.1 he)
  exact absurd (hall v hv) (not_le.2 hlt)

/-- **The epidemic quasimetric** `ε(x, y) = |Ω(x, d_G(x, y))| + |Ω(y, d_G(x, y))|`, for vertices
of a connected graph (for vertices of different components `d_G = 0` and `ε = 0`).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 3 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def epidemicDist (x y : V) : ℕ :=
  ballEdgeCount G x (G.dist x y) + ballEdgeCount G y (G.dist x y)

/-- **The discrepancy** `δ(a, b) = R_eff(a, b) ε(a, b) / d_G(a, b)²` between the epidemic
quasimetric and the effective resistance, for distinct vertices of a connected graph (`δ(a, a) = 0`
by the convention `x / 0 = 0`, and `δ(a, b) = 0` for vertices of different components).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 7 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def discrepancy (a b : V) : ℝ :=
  G.effectiveResistance a b * epidemicDist G a b / (G.dist a b : ℝ) ^ 2

/-- The epidemic quasimetric is symmetric. -/
theorem epidemicDist_comm (x y : V) : epidemicDist G x y = epidemicDist G y x := by
  unfold epidemicDist
  rw [SimpleGraph.dist_comm, add_comm]

/-- **The epidemic quasimetric is positive on distinct vertices of a component**: the first edge of
a shortest path from `x` to `y` lies in `Ω(x, d_G(x, y))`. -/
theorem epidemicDist_pos {x y : V} (hr : G.Reachable x y) (hxy : x ≠ y) :
    0 < epidemicDist G x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ w _ h q =>
    have hd : 1 ≤ G.dist x y := by
      rw [← hp]
      simp
    unfold epidemicDist ballEdgeCount
    refine Nat.add_pos_left (Finset.card_pos.2 ⟨s(x, w), ?_⟩) _
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨h, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · simp
    · rw [SimpleGraph.edist_eq_one_iff_adj.2 h]
      exact_mod_cast hd

/-- **The complete graph on `n + 1` vertices with a pendant vertex.** The vertices are the
`n + 1` vertices of the complete graph, `some i`, and a new vertex `none` adjacent only to
`some 0`. -/
def completeWithPendant (n : ℕ) : SimpleGraph (Option (Fin (n + 1))) :=
  SimpleGraph.fromRel fun x y => (x ≠ none ∧ y ≠ none) ∨ (x = none ∧ y = some 0)

instance (n : ℕ) : DecidableRel (completeWithPendant n).Adj := fun x y =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ x y).symm

end Domains.Biology.Epidemiology.EpidemicQuasimetric
