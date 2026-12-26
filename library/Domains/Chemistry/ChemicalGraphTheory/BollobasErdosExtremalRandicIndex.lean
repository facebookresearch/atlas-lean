/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Star
public import MathlibExt.Combinatorics.SimpleGraph.BollobasErdosRandicIndex

import Mathlib.Tactic.Ring

/-!
# Bollobás–Erdős extremal Randić connectivity index theorem

Bridges `SimpleGraph.randicIndex` and `SimpleGraph.sqrt_sub_one_le_randicIndex` from `MathlibExt`
to `Domains.Chemistry.ChemicalGraphTheory.randicConnectivityIndex` on `SimpleGraph (Fin n)`.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

private theorem randicConnectivityIndex_eq_randicIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    randicConnectivityIndex G = SimpleGraph.randicIndex G := by
  let term : Fin n → Fin n → ℝ := fun u v =>
    if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0
  have hdouble : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) =
      ∑ u : Fin n, ∑ v : Fin n, term u v := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp [G.mem_neighborFinset]
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, term u v =
      2 * randicConnectivityIndex G := by
    have hpt : ∀ u v : Fin n, term u v =
        (if u < v ∧ G.Adj u v then
          1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0) +
        (if v < u ∧ G.Adj v u then
          1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ)) else 0) := by
      intro u v
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hnv : ¬ v < u := not_lt_of_gt huv
        by_cases hadj : G.Adj u v <;> simp [term, huv, hnv, hadj]
      · simp [term]
      · have hnu : ¬ u < v := not_lt_of_gt hvu
        by_cases hadj : G.Adj u v
        · simp [term, hvu, hnu, hadj, hadj.symm, mul_comm]
        · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
          simp [term, hvu, hnu, hadj, hadj']
    simp_rw [hpt, Finset.sum_add_distrib]
    have hswap : (∑ x : Fin n, ∑ y : Fin n,
        if y < x ∧ G.Adj y x then
          1 / Real.sqrt ((G.degree y : ℝ) * (G.degree x : ℝ)) else 0) =
        randicConnectivityIndex G := by
      rw [Finset.sum_comm]
      rfl
    change randicConnectivityIndex G + _ = 2 * randicConnectivityIndex G
    rw [hswap, two_mul]
  rw [SimpleGraph.randicIndex, hdouble, hsplit]
  ring

/-- **Bollobás–Erdős extremal Randić connectivity index theorem.** Let $G$ be a finite simple
graph on $n \ge 2$ vertices with no isolated vertices, so that every vertex degree $d_v$ is at
least $1$. Then its Randić index $R(G) = \sum_{uv \in E(G)} 1/\sqrt{d_u d_v}$ satisfies
$R(G) \ge \sqrt{n - 1}$, with equality if and only if $G$ is isomorphic to the star
$K_{1,n-1}$, the graph in which one vertex is adjacent to every other vertex and there are no
other edges.

Source: X. Li and Y. Shi, *A survey on the Randić index*, MATCH Communications in Mathematical
and in Computer Chemistry 59 (2008) 127–156 (Theorem 2.13, p. 131), which states that the star
attains the minimum of $R$ over the graphs of order $n$ without isolated vertices, crediting
B. Bollobás and P. Erdős (1998) and, independently, L. Pavlović and I. Gutman (2001); S. O and
Y. Shi, *Sharp bounds for the Randić index of graphs with given minimum and maximum degree*,
Discrete Applied Mathematics 247 (2018) 111–115, https://doi.org/10.1016/j.dam.2018.03.064;
read in arXiv version 1705.05963v1 (Section 1, p. 2), which states that every graph of order $n$
without isolated vertices has $R \ge \sqrt{n - 1}$, with equality if and only if it is a star,
crediting B. Bollobás and P. Erdős (1998). -/
public theorem sqrt_sub_one_le_randicConnectivityIndex (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (hdeg : ∀ v : Fin n, 1 ≤ G.degree v) :
    Real.sqrt ((n : ℝ) - 1) ≤ randicConnectivityIndex G ∧
      (randicConnectivityIndex G = Real.sqrt ((n : ℝ) - 1) ↔
        ∃ c : Fin n, Nonempty (G ≃g SimpleGraph.starGraph c)) := by
  rw [randicConnectivityIndex_eq_randicIndex]
  simpa only [Fintype.card_fin] using
    SimpleGraph.sqrt_sub_one_le_randicIndex G (by simpa only [Fintype.card_fin]) hdeg

end WantedExt.Chemistry.ChemicalGraphTheory
