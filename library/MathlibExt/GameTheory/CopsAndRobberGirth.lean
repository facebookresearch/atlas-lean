/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# δ − 1 cops cannot catch the robber on a graph of minimum degree δ and girth at least 5 or no cycle

How many cops does it take to catch a robber on a graph? The cops stand on vertices, then the
robber chooses his vertex; in turn each cop moves along an edge or stays, and then the robber moves
along an edge or stays, all of them seeing every position. The robber is caught when a cop stands on
his vertex. On a finite simple graph with girth at least $5$ or no cycle, and with every degree at
least $\delta \ge 1$, the robber escapes $\delta - 1$ cops for ever, from every placement of the
cops, with a suitable start: he keeps every cop away from his vertex and its neighbors, since
without triangles and cycles of length $4$ each cop stands on or next to at most one of his
neighbors.

**Setting.** Graphs are Mathlib's simple graphs on a finite set of vertices; the girth condition is
$5 \le$ `SimpleGraph.egirth`, which is infinite on graphs without cycles, and the degree condition
is $\delta \le$ `SimpleGraph.minDegree`. The $k$ cops form a family of vertices indexed by
$\{0, \dots, k - 1\}$.

* `CopStep`: each cop moves along an edge or stays.
* `RobberEscapes`: the robber escapes $k$ cops for ever, from every placement of the cops, with a
  suitable start.
* `robberEscapes`: on a finite simple graph with girth at least $5$ or no cycle and minimum degree
  at least $\delta \ge 1$, the robber escapes $\delta - 1$ cops.

## References

* M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Applied Mathematics 8 (1984).
-/

@[expose] public section

namespace MetaMathlibExt.CopsAndRobberGirth

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **One move of the cops: each cop moves along an edge or stays.** For a simple graph $G$ and two
families $c$ and $c'$ of $k$ vertices, $c'_j = c_j$ or $c_j$ and $c'_j$ are adjacent, for every
$j < k$.

Source: the rules of M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Applied
Mathematics 8 (1984); introduced here as notation. -/
def CopStep {k : ℕ} (c c' : Fin k → V) : Prop := ∀ j, c' j = c j ∨ G.Adj (c j) (c' j)

/-- **The robber escapes $k$ cops for ever, from every placement of the cops, with a suitable
start.** For a simple graph $G$ and $k$ cops who see the robber: there is a set $W$ of positions
(the cops' vertices $c$ and the robber's vertex $r$), the positions with the cops to move, such that
from every placement $c$ of the cops some start $r$ of the robber gives a position of $W$; in a
position of $W$ no cop stands on the robber; and from a position of $W$, after every move of the
cops no cop stands on the robber and some move of the robber along an edge, or staying, gives a
position of $W$ again.

Source: the game of M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Applied
Mathematics 8 (1984); introduced here as notation. -/
def RobberEscapes (k : ℕ) : Prop :=
  ∃ W : Set ((Fin k → V) × V), (∀ c, ∃ r, (c, r) ∈ W) ∧
    ∀ c r, (c, r) ∈ W → (∀ j, c j ≠ r) ∧
      ∀ c', CopStep G c c' → (∀ j, c' j ≠ r) ∧ ∃ r', (r' = r ∨ G.Adj r r') ∧ (c', r') ∈ W

-- Girth at least 5: no triangle.
private theorem not_triangle (hg : 5 ≤ G.egirth) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : False := by
  have h1 := G.ne_of_adj hab
  have h2 := G.ne_of_adj hbc
  have h3 := G.ne_of_adj hca
  have hw := (le_egirth.1 hg) a (.cons hab (.cons hbc (.cons hca .nil))) (by
    rw [Walk.cons_isCycle_iff]
    simp only [Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
      Walk.edges_cons, Walk.edges_nil, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk, Walk.IsPath.nil, List.not_mem_nil, or_false, true_and]
    grind)
  simp only [Walk.length_cons, Walk.length_nil] at hw
  exact absurd hw (by decide)

-- Girth at least 5: no cycle of length 4.
private theorem not_square (hg : 5 ≤ G.egirth) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 := G.ne_of_adj hab
  have h2 := G.ne_of_adj hbc
  have h3 := G.ne_of_adj hcd
  have h4 := G.ne_of_adj hda
  have hw := (le_egirth.1 hg) a (.cons hab (.cons hbc (.cons hcd (.cons hda .nil)))) (by
    rw [Walk.cons_isCycle_iff]
    simp only [Walk.cons_isPath_iff, Walk.support_cons, Walk.support_nil, List.mem_cons,
      Walk.edges_cons, Walk.edges_nil, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk, Walk.IsPath.nil, List.not_mem_nil, or_false, true_and]
    grind)
  simp only [Walk.length_cons, Walk.length_nil] at hw
  exact absurd hw (by decide)

-- A vertex other than `v` stands on or next to at most one neighbor of `v`.
private theorem eq_of_blocks (hg : 5 ≤ G.egirth) {v u w w' : V} (huv : u ≠ v) (hw : G.Adj v w)
    (hw' : G.Adj v w') (hb : u = w ∨ G.Adj u w) (hb' : u = w' ∨ G.Adj u w') : w = w' := by
  rcases hb with rfl | hb <;> rcases hb' with rfl | hb'
  · rfl
  · exact (not_triangle G hg hw hb' hw'.symm).elim
  · exact (not_triangle G hg hw' hb hw.symm).elim
  · by_contra hne
    exact not_square G hg hw hb.symm hb' hw'.symm huv.symm hne

-- With fewer cops than neighbors of `v`, none of them on `v`, some neighbor of `v` has no cop on
-- it or next to it.
private theorem exists_free [Fintype V] [DecidableRel G.Adj] (hg : 5 ≤ G.egirth) {k : ℕ}
    (c : Fin k → V) {v : V} (hv : ∀ j, c j ≠ v) (hk : k < G.degree v) :
    ∃ w, G.Adj v w ∧ ∀ j, c j ≠ w ∧ ¬ G.Adj (c j) w := by
  classical
  set B := univ.biUnion fun j => (G.neighborFinset v).filter fun w => c j = w ∨ G.Adj (c j) w
  have hB : #B ≤ k := by
    refine card_biUnion_le.trans ?_
    calc ∑ j : Fin k, #((G.neighborFinset v).filter fun w => c j = w ∨ G.Adj (c j) w)
        ≤ ∑ _j : Fin k, 1 := by
          refine sum_le_sum fun j _ => card_le_one.2 fun w hw w' hw' => ?_
          simp only [mem_filter, mem_neighborFinset] at hw hw'
          exact eq_of_blocks G hg (hv j) hw.1 hw'.1 hw.2 hw'.2
      _ = k := by simp
  obtain ⟨w, hw, hwB⟩ := exists_mem_notMem_of_card_lt_card
    (s := B) (t := G.neighborFinset v) (by rw [card_neighborFinset_eq_degree]; omega)
  rw [mem_neighborFinset] at hw
  refine ⟨w, hw, fun j => ?_⟩
  by_contra h
  exact hwB (mem_biUnion.2
    ⟨j, mem_univ _, mem_filter.2 ⟨(G.mem_neighborFinset v w).2 hw, by tauto⟩⟩)

/-- **On a finite simple graph with girth at least $5$ or no cycle and minimum degree at least
$\delta \ge 1$, the robber escapes $\delta - 1$ cops.** For a finite simple graph $G$ with $5 \le$
the extended girth of $G$, which holds also when $G$ has no cycle, and with every degree at least
$\delta \ge 1$, the robber escapes $\delta - 1$ cops for ever, from every placement of the cops,
with a suitable start.

Source: in substance, M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Applied
Mathematics 8 (1984). Derived here: this statement. -/
theorem robberEscapes [Fintype V] [DecidableRel G.Adj] (hg : 5 ≤ G.egirth) {δ : ℕ} (hδ : 1 ≤ δ)
    (hdeg : δ ≤ G.minDegree) : RobberEscapes G (δ - 1) := by
  classical
  -- the invariant: no cop on the robber or next to it
  refine ⟨{x | ∀ j, x.1 j ≠ x.2 ∧ ¬ G.Adj (x.1 j) x.2}, fun c => ?_, fun c r hcr => ?_⟩
  · -- some vertex is free of cops, since there are more than `δ` vertices
    have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [minDegree_of_subsingleton] at hdeg
      omega
    obtain ⟨x⟩ := hne
    have hcard : δ < Fintype.card V :=
      hdeg.trans_lt ((G.minDegree_le_degree x).trans_lt (G.degree_lt_card_verts x))
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image c) (t := univ)
      (by rw [card_univ]; exact card_image_le.trans_lt (by rw [card_univ, Fintype.card_fin]; omega))
    have hv' : ∀ j, c j ≠ v := fun j h => hv (mem_image.2 ⟨j, mem_univ _, h⟩)
    obtain ⟨w, -, hw⟩ := exists_free G hg c hv'
      (by have := G.minDegree_le_degree v; omega)
    exact ⟨w, hw⟩
  · simp only [Set.mem_ofPred_eq] at hcr
    refine ⟨fun j => (hcr j).1, fun c' hc' => ?_⟩
    have hc'r : ∀ j, c' j ≠ r := by
      intro j h
      rcases hc' j with h' | h'
      · exact (hcr j).1 (h'.symm.trans h)
      · exact (hcr j).2 (h ▸ h')
    obtain ⟨w, hrw, hw⟩ := exists_free G hg c' hc'r
      (by have := G.minDegree_le_degree r; omega)
    exact ⟨hc'r, w, Or.inr hrw, hw⟩

end MetaMathlibExt.CopsAndRobberGirth
