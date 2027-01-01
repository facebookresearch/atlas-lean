/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.AStar.Consistent

/-!
# Landmark heuristics for A*

Fix a finite set `L` of landmark vertices and run Dijkstra's algorithm (`dijkstra`) from each of
them, so that `d ℓ v` is the shortest-path distance from the landmark `ℓ` to `v`, or `none` when
`v` is unreachable from `ℓ`. For a goal `g`, the landmark heuristic (`landmarkHeuristic`) is
`h v = max over ℓ ∈ L of (d ℓ g - d ℓ v)`, with truncated subtraction, a term being `0` when
either distance is infinite. By the triangle inequality `d ℓ g ≤ d ℓ v + dist v g` each term is a
lower bound on the distance from `v` to `g`.

`landmarkHeuristic_consistent`: the landmark heuristic is consistent (`Consistent`) and vanishes at
the goal. So it is admissible (`admissible_of_consistent`), and `aStar` with it returns optimal
path weights (`aStar_distance_realized`, `aStar_distance_minimal`); the tests apply both.

## Implementation notes

The edge inequality behind consistency is `d ℓ v ≤ d ℓ u + weight u v` on every edge `u → v`
with `d ℓ u` finite: a shortest walk to `u` extended by the edge (`HasPathWeight.snoc`) is a walk
to `v`, so `v` is reachable, its distance is finite (`dijkstra_distance_eq_none_iff`), and it is
at most that walk's weight (`dijkstra_distance_minimal`). Each landmark term is then consistent by
`(c - x) - (c - y) ≤ y - x` in `ℕ`, and a maximum of consistent heuristics is consistent.

Only the direction with distances *from* the landmarks is treated; the bound
`d v ℓ - d g ℓ`, with distances *to* the landmarks, needs Dijkstra's algorithm on the reversed
graph.

## References

* A. V. Goldberg and C. Harrelson, *Computing the shortest path: A\* search meets graph theory*,
  Proceedings of the Sixteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 2005
  (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AStar

open Cslib.Algorithms.Lean.DirectedAdjacency

variable {n : ℕ}

/-- **Landmark heuristic.** Let $G$ be a directed graph on the vertices $\{0, \dots, n-1\}$ with
natural edge weights $w$, let $L$ be a finite set of vertices (the landmarks) and let $g$ be a
vertex (the goal). For a landmark $\ell$ and a vertex $v$, let $d_\ell(v)$ be the distance from
$\ell$ to $v$ computed by Dijkstra's algorithm, infinite when $v$ is unreachable from $\ell$. The
landmark heuristic assigns to each vertex $v$ the natural number
$$h(v) = \max_{\ell \in L} \max\bigl(d_\ell(g) - d_\ell(v), 0\bigr),$$
where a term is $0$ when $d_\ell(g)$ or $d_\ell(v)$ is infinite, and $h(v) = 0$ when $L$ is
empty.

Source: introduced here. Background: A. V. Goldberg and C. Harrelson, *Computing the shortest
path: A\* search meets graph theory*, Proceedings of the Sixteenth Annual ACM-SIAM Symposium on
Discrete Algorithms (SODA), 2005 (not read; unverified). -/
def landmarkHeuristic (graph : DirectedAdjacency (Fin n)) (weight : Fin n → Fin n → ℕ)
    (landmarks : Finset (Fin n)) (goal v : Fin n) : ℕ :=
  landmarks.sup fun ℓ =>
    match (dijkstra graph weight ℓ).ret.distance.get goal,
        (dijkstra graph weight ℓ).ret.distance.get v with
    | some dg, some dv => dg - dv
    | _, _ => 0

-- One landmark term is consistent along an edge.
private theorem landmark_term_le {graph : DirectedAdjacency (Fin n)}
    {weight : Fin n → Fin n → ℕ} (ℓ goal : Fin n) {u v : Fin n} (edge : graph.Edge u v) :
    (match (dijkstra graph weight ℓ).ret.distance.get goal,
        (dijkstra graph weight ℓ).ret.distance.get u with
      | some dg, some du => dg - du
      | _, _ => 0) ≤
    weight u v +
      (match (dijkstra graph weight ℓ).ret.distance.get goal,
          (dijkstra graph weight ℓ).ret.distance.get v with
        | some dg, some dv => dg - dv
        | _, _ => 0) := by
  rcases hg : (dijkstra graph weight ℓ).ret.distance.get goal with _ | dg
  · simp
  rcases hu : (dijkstra graph weight ℓ).ret.distance.get u with _ | du
  · simp
  -- The edge inequality: `v` is reachable and `d ℓ v ≤ d ℓ u + weight u v`.
  have hwalk : HasPathWeight graph weight ℓ v (du + weight u v) :=
    (dijkstra_distance_realized graph weight ℓ u du hu).snoc edge
  have hreach : graph.Reachable ℓ v :=
    (reachable_iff_exists_hasPathWeight graph weight ℓ v).2 ⟨_, hwalk⟩
  rcases hv : (dijkstra graph weight ℓ).ret.distance.get v with _ | dv
  · exact absurd hreach ((dijkstra_distance_eq_none_iff graph weight ℓ v).1 hv)
  have hle := dijkstra_distance_minimal graph weight ℓ v dv _ hv hwalk
  simp only
  omega

/-- **Landmark heuristics are consistent.** Let $G$ be a directed graph on the vertices
$\{0, \dots, n-1\}$ with natural edge weights $w$, let $L$ be a finite set of landmark vertices and
let $g$ be a goal vertex. Let $h$ be the landmark heuristic: for each vertex $v$,
$h(v) = \max_{\ell \in L} \max\bigl(d_\ell(g) - d_\ell(v), 0\bigr)$, where $d_\ell(x)$ is the
distance from $\ell$ to $x$ computed by Dijkstra's algorithm and a term is $0$ when either
distance is infinite. Then:

1. $h$ is consistent: $h(u) \le w(u, v) + h(v)$ for every edge $u \to v$ of $G$;
2. $h(g) = 0$.

Source: derived here. Background: A. V. Goldberg and C. Harrelson, *Computing the shortest path:
A\* search meets graph theory*, Proceedings of the Sixteenth Annual ACM-SIAM Symposium on Discrete
Algorithms (SODA), 2005 (not read; unverified). -/
theorem landmarkHeuristic_consistent (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → ℕ) (landmarks : Finset (Fin n)) (goal : Fin n) :
    Consistent graph weight (landmarkHeuristic graph weight landmarks goal) ∧
      landmarkHeuristic graph weight landmarks goal goal = 0 := by
  refine ⟨fun u v edge => ?_, ?_⟩
  · refine Finset.sup_le fun ℓ hℓ => (landmark_term_le ℓ goal edge).trans ?_
    exact Nat.add_le_add_left
      (Finset.le_sup (f := fun ℓ =>
        match (dijkstra graph weight ℓ).ret.distance.get goal,
            (dijkstra graph weight ℓ).ret.distance.get v with
        | some dg, some dv => dg - dv
        | _, _ => 0) hℓ) _
  · refine Nat.eq_zero_of_le_zero (Finset.sup_le fun ℓ _ => ?_)
    rcases (dijkstra graph weight ℓ).ret.distance.get goal with _ | dg
    · simp
    · simp

end Cslib.Algorithms.Lean.AStar
