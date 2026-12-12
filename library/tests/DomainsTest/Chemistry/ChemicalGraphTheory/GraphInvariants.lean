/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Topological indices of small graphs

The Szeged index of $K_2$, $P_3$ and $K_3$ is $1$, $4$ and $3$; the Randić index of $K_2$ and
$P_3$ is $1$ and $\sqrt{2}$; the Zagreb indices of $K_{1,5} \cup K_3$ are $42$ and $37$; the
Hosoya index of $K_2$ and $P_3$ is $2$ and $3$; the Estrada index of the edgeless graph on $n$
vertices is $n$. The checks also cover the sides of an edge, the Djoković–Winkler relation and
classes, and the benzenoid graph of a single hexagon.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

/-- The path $P_3$ on the vertices $0, 1, 2$, with edges $01$ and $12$. -/
private def path3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun a b : Fin 3 ↦ a.val + 1 = b.val

/-- Adjacency in $P_3$ is decidable. -/
private instance : DecidableRel path3.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 3 ↦ a.val + 1 = b.val).Adj

/- This graph is the path on three vertices. -/
example : path3 = SimpleGraph.pathGraph 3 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [path3, SimpleGraph.pathGraph_adj]

/-- Distances in a complete graph. -/
private theorem dist_top {k : ℕ} (a b : Fin k) :
    (⊤ : SimpleGraph (Fin k)).dist a b = if a = b then 0 else 1 := by
  split_ifs with h
  · subst h
    exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj a b).mpr h)

/-- Distances in $P_3$. -/
private theorem path3_dist (a b : Fin 3) :
    path3.dist a b = max a.val b.val - min a.val b.val := by
  have h01 : path3.Adj 0 1 := by decide
  have h12 : path3.Adj 1 2 := by decide
  have h02 : path3.dist 0 2 = 2 := by
    have hle : path3.dist 0 2 ≤ 2 :=
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons h01
        (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil))).trans_eq rfl
    have hr : path3.Reachable 0 2 := h01.reachable.trans h12.reachable
    have h0 : path3.dist 0 2 ≠ 0 := fun h ↦ absurd (hr.dist_eq_zero_iff.mp h) (by decide)
    have h1 : path3.dist 0 2 ≠ 1 := fun h ↦
      absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    omega
  fin_cases a <;> fin_cases b
  all_goals first
    | exact SimpleGraph.dist_self.trans (by decide)
    | exact (SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)).trans (by decide)
    | exact h02.trans (by decide)
    | exact (SimpleGraph.dist_comm.trans h02).trans (by decide)

/-! ### Szeged index -/

/- In $K_2$, exactly one vertex is closer to $0$ than to $1$. -/
example : szegedCloserVertexCount (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  simp only [szegedCloserVertexCount, dist_top, Nat.card_eq_fintype_card]
  decide +kernel

example : szegedIndexOfGraph (⊤ : SimpleGraph (Fin 2)) = 1 := by
  simp only [szegedIndexOfGraph, szegedCloserVertexCount, dist_top, Nat.card_eq_fintype_card]
  decide +kernel

example : szegedIndexOfGraph path3 = 4 := by
  simp only [szegedIndexOfGraph, szegedCloserVertexCount, path3_dist, Nat.card_eq_fintype_card]
  decide +kernel

example : szegedIndexOfGraph (⊤ : SimpleGraph (Fin 3)) = 3 := by
  simp only [szegedIndexOfGraph, szegedCloserVertexCount, dist_top, Nat.card_eq_fintype_card]
  decide +kernel

/-! ### Randić index -/

example : randicConnectivityIndex (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  simp only [randicConnectivityIndex, Fin.sum_univ_two]
  simp [hd]

example : randicConnectivityIndex path3 = Real.sqrt 2 := by
  have h0 : path3.degree 0 = 1 := by decide
  have h1 : path3.degree 1 = 2 := by decide
  have h2 : path3.degree 2 = 1 := by decide
  have a01 : path3.Adj 0 1 := by decide
  have a12 : path3.Adj 1 2 := by decide
  have a02 : ¬ path3.Adj 0 2 := by decide
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp [randicConnectivityIndex, Fin.sum_univ_three, h0, h1, h2, a01, a12, a02]
  rw [← two_mul, ← div_eq_mul_inv, div_eq_iff hs, hsq]

/-! ### Zagreb indices -/

example : zagrebFirstIndex starK15UnionTriangleGraph = 42 := by decide +kernel

example : zagrebSecondIndex starK15UnionTriangleGraph = 37 := by decide +kernel

example : starK15UnionTriangleGraph.edgeFinset.card = 8 := by decide +kernel

example : starK15UnionTriangleGraph.degree 0 = 5 := by decide +kernel

/-! ### Hosoya index -/

example : hosoyaMatchingIndex (⊤ : SimpleGraph (Fin 2)) = 2 := by decide +kernel

example : hosoyaMatchingIndex path3 = 3 := by decide +kernel

/-! ### Estrada index -/

/- The edgeless graph on $n$ vertices has every adjacency eigenvalue $0$, so its Estrada index
is $n$. -/
example (n : ℕ) : estradaSpectralIndex (⊥ : SimpleGraph (Fin n)) = n := by
  have h := ((⊥ : SimpleGraph (Fin n)).isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.mpr
    SimpleGraph.adjMatrix_bot
  unfold estradaSpectralIndex
  rw [h]
  simp

/-! ### Sides of an edge -/

/- Deleting the edge of $K_2$ leaves the vertex $0$ alone in its component. -/
example : treeEdgeComponentOrder (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  have hbot : (⊤ : SimpleGraph (Fin 2)).deleteEdges {s(0, 1)} = ⊥ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hsupp : ((⊥ : SimpleGraph (Fin 2)).connectedComponentMk 0).supp = {0} := by
    ext v
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_bot]
  unfold treeEdgeComponentOrder
  rw [hbot, hsupp, Nat.card_coe_set_eq, Set.ncard_singleton]

/-! ### Djoković–Winkler relation and classes -/

/- The edge of $K_2$ is related to itself. -/
example : djokovicWinklerRelated (⊤ : SimpleGraph (Fin 2)) s(0, 1) s(0, 1) := by
  refine ⟨0, 1, 0, 1, rfl, rfl, ?_⟩
  unfold SimpleGraph.crossedDistances
  rw [dist_top, dist_top, dist_top, dist_top]
  decide

/- $K_2$ has a single Djoković–Winkler class. -/
example : (djokovicWinklerClasses (⊤ : SimpleGraph (Fin 2))).card = 1 := by
  have h : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by decide +kernel
  simp [djokovicWinklerClasses, h]

/-! ### Hexagonal tiling and benzenoid graphs -/

example : hexagonCenterGraph.Adj (0, 0) (1, 0) := by decide +kernel

example : hexagonCenterGraph.Adj (0, 0) (-1, 1) := by decide +kernel

example : ¬ hexagonCenterGraph.Adj (0, 0) (1, 1) := by decide +kernel

/-- The vertex of the tiling shared by the hexagons with centres $(0, 0)$, $(1, 0)$ and
$(0, 1)$. -/
private def vertexA : HoneycombVertex := ⟨{(0, 0), (1, 0), (0, 1)}, by decide +kernel⟩

/-- The vertex of the tiling shared by the hexagons with centres $(0, 0)$, $(0, 1)$ and
$(-1, 1)$. -/
private def vertexB : HoneycombVertex := ⟨{(0, 0), (0, 1), (-1, 1)}, by decide +kernel⟩

/-- The two vertices as vertices of the benzenoid graph of the single hexagon $(0, 0)$. -/
private def benzeneA : BenzenoidVertex {(0, 0)} := ⟨vertexA, by decide +kernel⟩

/-- The second vertex of the benzenoid graph of the single hexagon $(0, 0)$. -/
private def benzeneB : BenzenoidVertex {(0, 0)} := ⟨vertexB, by decide +kernel⟩

/-- The two vertices are the ends of an edge of the hexagon $(0, 0)$. -/
private theorem benzene_adj : (benzenoidGraph {(0, 0)}).Adj benzeneA benzeneB := by
  rw [benzenoidGraph, SimpleGraph.fromRel_adj]
  decide +kernel

/- The elementary cut of an edge contains the edge. -/
example : s(benzeneA, benzeneB) ∈ benzenoidElementaryCut {(0, 0)} s(benzeneA, benzeneB) := by
  simp only [benzenoidElementaryCut, Set.mem_ofPred_eq]
  refine ⟨benzene_adj, benzeneA, benzeneB, benzeneA, benzeneB,
    (0, 0), (0, 1), 0, rfl, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro j hj
  exfalso
  omega

end Domains.Chemistry.ChemicalGraphTheory
