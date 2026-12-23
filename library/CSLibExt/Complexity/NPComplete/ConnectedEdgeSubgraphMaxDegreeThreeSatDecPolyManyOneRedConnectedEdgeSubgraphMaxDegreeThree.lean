/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThreeDefs
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Hasse
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness

/-!
# SAT reduces to connected edge-subgraph on graphs of maximum degree three

`satDec_polyManyOneRed_connectedEdgeSubgraphMaxDegreeThree` composes the SAT reduction to
directed Hamiltonian path with a polynomial-time graph construction. The output graph is
triangle-free and has maximum degree three. Any connected spanning line graph in it has
maximum degree two, and two leaves force that subgraph to be a path.

Each directed vertex has one selector for incoming arcs and one for outgoing arcs. A spanning
path through the selectors exists exactly when the directed graph has a Hamiltonian path
between its designated endpoints. The reduction uses an edge threshold of one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree

open Cslib.Complexity Cslib.Complexity.Karp
open _root_.SimpleGraph

/-- Adjacency in an unoriented list of edges. -/
private def Adjacent (es : List (ℕ × ℕ)) (v w : ℕ) : Prop :=
  (v, w) ∈ es ∨ (w, v) ∈ es

private theorem Adjacent.symm {es v w} (h : Adjacent es v w) : Adjacent es w v :=
  Or.symm h

private theorem Adjacent.mono {es fs v w} (h : Adjacent es v w) (hs : es ⊆ fs) :
    Adjacent fs v w :=
  Or.imp (fun h => hs h) (fun h => hs h) h

/-! ### A selector with any positive number of ports -/

/-- The second terminal of the selector. The selector with zero cells is a single vertex. -/
private def second (b m : ℕ) : ℕ :=
  if m = 0 then b else b + 2

/-- The edges of one cell and its two links into the remaining selector. -/
private def cell (b m : ℕ) : List (ℕ × ℕ) :=
  [(b + 1, b + 3), (b, b + 4), (b + 1, b + 4), (b + 2, b + 4),
   (b, b + 5), (b + 2, b + 5), (b + 6, b + 3), (second (b + 6) m, b + 5)]

/-- The selector has six vertices per cell and a final singleton. Each cell has one port. -/
private def selector : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | m + 1, b => cell b m ++ selector m (b + 6)

/-- The port of cell `j`. -/
private def port (b j : ℕ) : ℕ := b + 6 * j + 1

/-- A listing of the vertices from the first terminal to the second terminal. -/
private def traverse : ℕ → ℕ → List ℕ
  | 0, b => [b]
  | m + 1, b => ([b, b + 4, b + 1, b + 3] ++ traverse m (b + 6)) ++ [b + 5, b + 2]

/-- A listing of the vertices from the first terminal to the port of cell `j`. -/
private def traverseTo : ℕ → ℕ → ℕ → List ℕ
  | 0, b, _ => [b]
  | m + 1, b, 0 => ([b, b + 4, b + 2, b + 5] ++ (traverse m (b + 6)).reverse) ++
      [b + 3, b + 1]
  | m + 1, b, j + 1 => [b, b + 5, b + 2, b + 4, b + 1, b + 3] ++ traverseTo m (b + 6) j

private theorem traverse_head (m b : ℕ) : (traverse m b).head? = some b := by
  cases m <;> rfl

private theorem traverse_last (m b : ℕ) : (traverse m b).getLast? = some (second b m) := by
  cases m with
  | zero => rfl
  | succ m => rw [traverse, List.getLast?_append]; rfl

private theorem traverseTo_head (m b j : ℕ) : (traverseTo m b j).head? = some b := by
  cases m <;> cases j <;> rfl

private theorem traverseTo_last (m b j : ℕ) (h : j < m) :
    (traverseTo m b j).getLast? = some (port b j) := by
  induction m generalizing b j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => rw [traverseTo, List.getLast?_append]; rfl
    | succ j =>
      rw [traverseTo, List.getLast?_append, ih _ _ (by omega)]
      simp [port, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem traverse_length (m b : ℕ) : (traverse m b).length = 6 * m + 1 := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    simp [traverse, ih]
    omega

private theorem traverseTo_length (m b j : ℕ) : (traverseTo m b j).length = 6 * m + 1 := by
  induction m generalizing b j with
  | zero => rfl
  | succ m ih =>
    cases j <;> simp [traverseTo, traverse_length, ih] <;> omega

private theorem traverse_mem (m b v : ℕ) :
    v ∈ traverse m b ↔ b ≤ v ∧ v < b + 6 * m + 1 := by
  induction m generalizing b with
  | zero => simp [traverse]; omega
  | succ m ih => simp [traverse, ih]; omega

private theorem traverseTo_mem (m b j v : ℕ) :
    v ∈ traverseTo m b j ↔ b ≤ v ∧ v < b + 6 * m + 1 := by
  induction m generalizing b j with
  | zero => simp [traverseTo]; omega
  | succ m ih =>
    cases j <;> simp [traverseTo, traverse_mem, ih] <;> omega

private theorem selector_append {r : ℕ → ℕ → Prop} {l k : List ℕ} {v w : ℕ}
    (hl : l.IsChain r) (hk : k.IsChain r) (hv : l.getLast? = some v)
    (hw : k.head? = some w) (h : r v w) : (l ++ k).IsChain r := by
  refine List.isChain_append.mpr ⟨hl, hk, ?_⟩
  intro a ha c hc
  obtain rfl := Option.some.inj (ha.symm.trans hv)
  obtain rfl := Option.some.inj (hc.symm.trans hw)
  exact h

private theorem traverse_chain (m b : ℕ) : (traverse m b).IsChain (Adjacent (selector m b)) := by
  induction m generalizing b with
  | zero => simp [traverse]
  | succ m ih =>
    rw [traverse]
    have hsub : selector m (b + 6) ⊆ selector (m + 1) b :=
      fun _ h => List.mem_append_right _ h
    refine selector_append (v := second (b + 6) m)
      (selector_append ?_ ((ih (b + 6)).imp fun _ _ h => h.mono hsub)
        rfl (traverse_head m (b + 6)) ?_)
      ?_ ?_ rfl ?_
    · simp [Adjacent, selector, cell]
    · simp [Adjacent, selector, cell]
    · simp [Adjacent, selector, cell]
    · rw [List.getLast?_append, traverse_last]; rfl
    · simp [Adjacent, selector, cell]

private theorem traverseTo_chain (m b j : ℕ) :
    (traverseTo m b j).IsChain (Adjacent (selector m b)) := by
  induction m generalizing b j with
  | zero => simp [traverseTo]
  | succ m ih =>
    have hsub : selector m (b + 6) ⊆ selector (m + 1) b :=
      fun _ h => List.mem_append_right _ h
    cases j with
    | zero =>
      rw [traverseTo]
      have hr : ((traverse m (b + 6)).reverse).IsChain (Adjacent (selector (m + 1) b)) :=
        List.isChain_reverse.mpr ((traverse_chain m (b + 6)).imp fun _ _ h => h.symm.mono hsub)
      refine selector_append (v := b + 6)
        (selector_append (w := second (b + 6) m) ?_ hr rfl (by simp [traverse_last]) ?_)
        ?_ ?_ rfl ?_
      · simp [Adjacent, selector, cell]
      · simp [Adjacent, selector, cell]
      · simp [Adjacent, selector, cell]
      · rw [List.getLast?_append, List.getLast?_reverse, traverse_head]; rfl
      · simp [Adjacent, selector, cell]
    | succ j =>
      rw [traverseTo]
      refine selector_append ?_ ((ih (b + 6) j).imp fun _ _ h => h.mono hsub)
        rfl (traverseTo_head m (b + 6) j) ?_
      · simp [Adjacent, selector, cell]
      · simp [Adjacent, selector, cell]

/-- The first side of the selector's bipartition, including its ports and terminals. -/
private abbrev firstSide (b v : ℕ) : Prop := (v - b) % 6 < 3

private theorem selector_bounds {m b u v : ℕ} (h : (u, v) ∈ selector m b) :
    (b ≤ u ∧ u < b + 6 * m + 1) ∧ (b ≤ v ∧ v < b + 6 * m + 1) ∧
      firstSide b u ∧ ¬ firstSide b v ∧ v < b + 6 * m := by
  induction m generalizing b with
  | zero => simp [selector] at h
  | succ m ih =>
    simp only [selector, List.mem_append] at h
    rcases h with h | h
    · unfold firstSide
      by_cases hm : m = 0
      all_goals
        simp only [cell, second, hm, ite_true, ite_false, List.mem_cons,
          Prod.mk.injEq, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h | h | h | h <;> omega
    · have hh := ih h
      unfold firstSide at hh ⊢
      omega

private theorem selector_nodup (m b : ℕ) : (selector m b).Nodup := by
  induction m generalizing b with
  | zero => simp [selector]
  | succ m ih =>
    rw [selector, List.nodup_append]
    refine ⟨?_, ih _, ?_⟩
    · by_cases hm : m = 0 <;>
        simp [cell, second, hm, List.nodup_cons, Prod.mk.injEq]
      omega
    · rintro ⟨u, v⟩ h _ ht rfl
      have hb := selector_bounds ht
      simp only [cell, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      omega

/-- Neighbors at local position `r` in cell `j`. -/
private def neighborsAt (m b j r : ℕ) : List ℕ :=
  let c := b + 6 * j
  if j = m then [c - 3, c - 1] else
    match r with
    | 0 => [c + 4, c + 5] ++ (if j = 0 then [] else [c - 3])
    | 1 => [c + 3, c + 4]
    | 2 => [c + 4, c + 5] ++ (if j = 0 then [] else [c - 1])
    | 3 => [c + 1, c + 6]
    | 4 => [c, c + 1, c + 2]
    | _ => [c, c + 2, second (c + 6) (m - (j + 1))]

/-- A list containing the neighbors of a selector vertex in the selector. -/
private def selectorNeighbors (m b v : ℕ) : List ℕ :=
  neighborsAt m b ((v - b) / 6) ((v - b) % 6)

private theorem selector_mem_cells {m b e} :
    e ∈ selector m b ↔ ∃ j < m, e ∈ cell (b + 6 * j) (m - (j + 1)) := by
  induction m generalizing b with
  | zero => simp [selector]
  | succ m ih =>
    rw [selector, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, by omega, by simpa⟩
      · refine ⟨j + 1, by omega, ?_⟩
        convert h using 2 <;> omega
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact .inl (by simpa using h)
      | succ j =>
        refine .inr ⟨j, by omega, ?_⟩
        convert h using 2 <;> omega

private theorem selectorNeighbors_index (m b j r : ℕ) (hr : r < 6) :
    selectorNeighbors m b (b + 6 * j + r) = neighborsAt m b j r := by
  unfold selectorNeighbors
  rw [show (b + 6 * j + r - b) / 6 = j by omega,
    show (b + 6 * j + r - b) % 6 = r by omega]

private theorem selectorNeighbors_of_mem {m b u v : ℕ} (h : (u, v) ∈ selector m b) :
    v ∈ selectorNeighbors m b u ∧ u ∈ selectorNeighbors m b v := by
  obtain ⟨j, hj, h⟩ := selector_mem_cells.mp h
  let c := b + 6 * j
  have hjm : j ≠ m := by omega
  have h0 : selectorNeighbors m b (c + 0) = [c + 4, c + 5] ++
      (if j = 0 then [] else [c - 3]) := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 0 (by decide)
  have h1 : selectorNeighbors m b (c + 1) = [c + 3, c + 4] := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 1 (by decide)
  have h2 : selectorNeighbors m b (c + 2) = [c + 4, c + 5] ++
      (if j = 0 then [] else [c - 1]) := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 2 (by decide)
  have h3 : selectorNeighbors m b (c + 3) = [c + 1, c + 6] := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 3 (by decide)
  have h4 : selectorNeighbors m b (c + 4) = [c, c + 1, c + 2] := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 4 (by decide)
  have h5 : selectorNeighbors m b (c + 5) = [c, c + 2, second (c + 6) (m - (j + 1))] := by
    simpa [neighborsAt, c, hjm] using selectorNeighbors_index m b j 5 (by decide)
  simp only [Nat.add_zero] at h0
  change (u, v) ∈ cell c (m - (j + 1)) at h
  simp only [cell, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try solve | simp [h0, h1, h2, h3, h4, h5]
  · have hn := selectorNeighbors_index m b (j + 1) 0 (by decide)
    have he : b + 6 * (j + 1) = c + 6 := by dsimp [c]; omega
    rw [Nat.add_zero, he] at hn
    by_cases h : j + 1 = m
    · simp [hn, neighborsAt, h, h3]
      omega
    · simp [hn, neighborsAt, he, h, h3]
  · have he : b + 6 * (j + 1) = c + 6 := by dsimp [c]; omega
    by_cases h : j + 1 = m
    · have hn := selectorNeighbors_index m b (j + 1) 0 (by decide)
      have hm : m - (j + 1) = 0 := by omega
      rw [Nat.add_zero, he] at hn
      simp [hn, neighborsAt, h, h5, second]
      omega
    · have hn := selectorNeighbors_index m b (j + 1) 2 (by decide)
      have hm : m - (j + 1) ≠ 0 := by omega
      rw [he] at hn
      simp [hn, neighborsAt, he, h, hm, h5, second]

private theorem selectorNeighbors_length (m b v : ℕ) :
    (selectorNeighbors m b v).length ≤ 3 := by
  unfold selectorNeighbors neighborsAt
  dsimp only
  by_cases hm : (v - b) / 6 = m
  · simp [hm]
  simp only [hm, ite_false]
  split <;> simp only [List.length_append, List.length_cons, List.length_nil]
  all_goals
    first | decide | split <;> simp

private theorem selectorNeighbors_term (m b : ℕ) (hm : 0 < m) :
    (selectorNeighbors m b b).length = 2 := by
  have h := selectorNeighbors_index m b 0 0 (by decide)
  simpa [neighborsAt, show 0 ≠ m by omega] using congrArg List.length h

private theorem selectorNeighbors_port (m b j : ℕ) (hj : j < m) :
    (selectorNeighbors m b (port b j)).length = 2 := by
  have h := selectorNeighbors_index m b j 1 (by decide)
  simpa [neighborsAt, port, show j ≠ m by omega] using congrArg List.length h

/-! ### Paths and line graphs -/

/-- The edge with left endpoint `i` in the path graph on `n + 1` vertices. -/
private def pathEdge {n : ℕ} (i : Fin n) : (pathGraph (n + 1)).edgeSet :=
  ⟨s(i.castSucc, i.succ), (mem_edgeSet _).mpr (pathGraph_adj.mpr (.inl rfl))⟩

private theorem pathEdge_bijective (n : ℕ) : Function.Bijective (@pathEdge n) := by
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    simp only [pathEdge, Sym2.eq_iff] at he
    apply Fin.ext
    rcases he with ⟨h, _⟩ | ⟨h, h'⟩
    · exact congrArg (Fin.val : Fin (n + 1) → ℕ) h
    · have := congrArg Fin.val h
      have := congrArg Fin.val h'
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases pathGraph_adj.mp ((mem_edgeSet _).mp he) with h | h
      · refine ⟨⟨a, by have := b.isLt; omega⟩, Subtype.ext ?_⟩
        exact congrArg₂ (fun x y => s(x, y)) (Fin.ext rfl) (Fin.ext h)
      · refine ⟨⟨b, by have := a.isLt; omega⟩, Subtype.ext ?_⟩
        change s((⟨b, _⟩ : Fin n).castSucc, (⟨b, _⟩ : Fin n).succ) = s(a, b)
        exact Sym2.eq_iff.mpr (.inr ⟨Fin.ext rfl, Fin.ext h⟩)

/-- A triangle-free line graph has at most two neighbors at each vertex. -/
private theorem degree_le_two_of_lineGraph {n : ℕ} {G : _root_.SimpleGraph (Fin n)}
    (htriangle : ∀ {a b c}, G.Adj a b → G.Adj a c → ¬ G.Adj b c)
    (hline : MetaMathlibExt.SimpleGraph.IsLineGraph G) (v : Fin n) :
    haveI := Classical.decRel G.Adj
    G.degree v ≤ 2 := by
  classical
  change (G.neighborFinset v).card ≤ 2
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have ha' := (G.mem_neighborFinset v a).mp ha
  have hb' := (G.mem_neighborFinset v b).mp hb
  have hc' := (G.mem_neighborFinset v c).mp hc
  obtain ⟨k, H, ⟨e⟩⟩ := hline
  obtain ⟨_, x, hx, hxa⟩ := lineGraph_adj_iff_exists.mp (e.map_adj_iff.mpr ha')
  obtain ⟨_, y, hy, hyb⟩ := lineGraph_adj_iff_exists.mp (e.map_adj_iff.mpr hb')
  obtain ⟨_, z, hz, hzc⟩ := lineGraph_adj_iff_exists.mp (e.map_adj_iff.mpr hc')
  have distinct {i j : Fin n} {u : Fin k} (hvi : G.Adj v i) (hvj : G.Adj v j)
      (hij : i ≠ j) (hi : u ∈ (e i : Sym2 (Fin k))) (hj : u ∈ (e j : Sym2 (Fin k))) :
      False := htriangle hvi hvj (e.map_adj_iff.mp (lineGraph_adj_iff_exists.mpr
        ⟨fun he => hij (e.injective he), u, hi, hj⟩))
  have hxy : x ≠ y := fun h => distinct ha' hb' hab hxa (h.symm ▸ hyb)
  have hxz : x ≠ z := fun h => distinct ha' hc' hac hxa (h.symm ▸ hzc)
  have hyz : y ≠ z := fun h => distinct hb' hc' hbc hyb (h.symm ▸ hzc)
  generalize he : (e v : Sym2 (Fin k)) = q at hx hy hz
  induction q using Sym2.ind with
  | h i j =>
    simp only [Sym2.mem_iff] at hx hy hz
    grind

private theorem pathGraph_isLineGraph (n : ℕ) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (pathGraph n) := by
  refine ⟨n + 1, pathGraph (n + 1), ⟨⟨Equiv.ofBijective pathEdge (pathEdge_bijective n), ?_⟩⟩⟩
  intro i j
  change (pathGraph (n + 1)).lineGraph.Adj (pathEdge i) (pathEdge j) ↔ (pathGraph n).Adj i j
  rw [lineGraph_adj_iff_exists, pathGraph_adj]
  constructor
  · rintro ⟨hne, v, hi, hj⟩
    have hne' : (i : ℕ) ≠ j := fun h => hne (congrArg pathEdge (Fin.ext h))
    simp only [pathEdge, Sym2.mem_iff] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      have hi' := congrArg Fin.val hi <;> have hj' := congrArg Fin.val hj <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hi' hj' <;> omega
  · intro h
    refine ⟨fun he => ?_, ?_⟩
    · have he' := congrArg Fin.val ((pathEdge_bijective n).injective he)
      omega
    · rcases h with h | h
      · exact ⟨i.succ, by simp [pathEdge], by exact Sym2.mem_iff.mpr (.inl (Fin.ext h))⟩
      · exact ⟨j.succ, by exact Sym2.mem_iff.mpr (.inl (Fin.ext h)), by simp [pathEdge]⟩

private theorem spanning_of_endpoint_degrees
    {n : ℕ} {G : _root_.SimpleGraph (Fin n)} {s t : Fin n}
    (hst : s ≠ t) (hc : G.Connected)
    (hs : (G.neighborSet s).ncard ≤ 1) (ht : (G.neighborSet t).ncard ≤ 1)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 2) :
    ∃ p : G.Walk s t, p.IsPath ∧ (∀ v, v ∈ p.support) ∧
      ∀ {v w}, G.Adj v w → p.toSubgraph.Adj v w := by
  obtain ⟨p, hp⟩ := (hc.preconnected s t).exists_isPath
  have hn : ¬p.Nil := fun h => hst h.eq
  have hclose {v w : Fin n} (hv : v ∈ p.support) (hw : G.Adj v w) :
      p.toSubgraph.Adj v w := by
    have hsub : p.toSubgraph.neighborSet v ⊆ G.neighborSet v :=
      fun _ h => p.toSubgraph.adj_sub h
    have hcard : (G.neighborSet v).ncard ≤ (p.toSubgraph.neighborSet v).ncard := by
      by_cases hvs : v = s
      · subst v
        simpa [hp.neighborSet_toSubgraph_startpoint hn] using hs
      by_cases hvt : v = t
      · subst v
        simpa [hp.neighborSet_toSubgraph_endpoint hn] using ht
      obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      have hi0 : i ≠ 0 := by rintro rfl; simp_all
      have hi' : i < p.length := by
        apply lt_of_le_of_ne hi
        rintro rfl
        simp_all
      rw [← he, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi']
      exact hdeg _
    have he := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
    change w ∈ p.toSubgraph.neighborSet v
    rw [he]
    exact hw
  have hv (v : Fin n) : v ∈ p.support := by
    have reach := (reachable_iff_reflTransGen (G := G) s v).mp (hc.preconnected s v)
    induction reach with
    | refl => exact p.start_mem_support
    | tail _ ha ih =>
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert ((hclose ih ha).symm))
  exact ⟨p, hp, hv, fun h => hclose (hv _) h⟩

private theorem feasible_of_chain {n : ℕ} {es : List (ℕ × ℕ)} (hn : 2 ≤ n)
    {p : List ℕ} (hp : p.Perm (List.range n)) (ha : p.IsChain (Adjacent es)) :
    ConnectedEdgeSubgraphFeasible (n, es, 1) := by
  classical
  have hl : p.length = n := hp.length_eq.trans List.length_range
  have hmem (u : ℕ) : u ∈ p ↔ u < n := hp.mem_iff.trans List.mem_range
  have hd := hp.nodup_iff.mpr List.nodup_range
  let f (i : Fin n) : Fin n := ⟨p[i]'(by omega), (hmem _).mp (List.getElem_mem _)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      apply Fin.ext
      exact (hd.getElem_inj_iff).mp (congrArg Fin.val he)
    · intro a
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((hmem _).mpr a.isLt)
      exact ⟨⟨i, by omega⟩, Fin.ext he⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf
  let H := (pathGraph n).map e
  let fs := es.filter fun a => decide (∃ u v : Fin n,
    (u.val, v.val) = a ∧ H.Adj u v)
  let hiso : pathGraph n ≃g H := Iso.map e _
  have hg : edgeGraph n fs = H := by
    ext u v
    rw [edgeGraph, fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · obtain ⟨a, b, he, hab⟩ := of_decide_eq_true ((List.mem_filter.mp h).2)
        exact (Fin.ext (Prod.mk.inj he).1) ▸ (Fin.ext (Prod.mk.inj he).2) ▸ hab
      · obtain ⟨a, b, he, hab⟩ := of_decide_eq_true ((List.mem_filter.mp h).2)
        exact (Fin.ext (Prod.mk.inj he).1) ▸ (Fin.ext (Prod.mk.inj he).2) ▸ hab.symm
    · intro h
      have hp' := (hiso.map_adj_iff (v := e.symm u) (w := e.symm v)).mp
        (by
          change H.Adj (e (e.symm u)) (e (e.symm v))
          simpa using h)
      rcases pathGraph_adj.mp hp' with hij | hji
      · have hadj := (List.isChain_iff_getElem.mp ha) (e.symm u).val
          (by have := (e.symm v).isLt; omega)
        have he₁ : p[(e.symm u).val]'(by have := (e.symm u).isLt; omega) = u.val :=
          congrArg Fin.val (e.apply_symm_apply u)
        have he₂ : p[(e.symm u).val + 1]'(by have := (e.symm v).isLt; omega) = v.val := by
          have hval : p[(e.symm v).val]'(by have := (e.symm v).isLt; omega) = v.val :=
            congrArg Fin.val (e.apply_symm_apply v)
          simpa only [hij] using hval
        rw [he₁, he₂] at hadj
        refine ⟨h.ne, hadj.imp ?_ ?_⟩
        · exact fun hmem' => List.mem_filter.mpr ⟨hmem', decide_eq_true ⟨u, v, rfl, h⟩⟩
        · exact fun hmem' => List.mem_filter.mpr ⟨hmem', decide_eq_true ⟨v, u, rfl, h.symm⟩⟩
      · have hadj := (List.isChain_iff_getElem.mp ha) (e.symm v).val
          (by have := (e.symm u).isLt; omega)
        have he₁ : p[(e.symm v).val]'(by have := (e.symm v).isLt; omega) = v.val :=
          congrArg Fin.val (e.apply_symm_apply v)
        have he₂ : p[(e.symm v).val + 1]'(by have := (e.symm u).isLt; omega) = u.val := by
          have hval : p[(e.symm u).val]'(by have := (e.symm u).isLt; omega) = u.val :=
            congrArg Fin.val (e.apply_symm_apply u)
          simpa only [hji] using hval
        rw [he₁, he₂] at hadj
        refine ⟨h.ne, hadj.symm.imp ?_ ?_⟩
        · exact fun hmem' => List.mem_filter.mpr ⟨hmem', decide_eq_true ⟨u, v, rfl, h⟩⟩
        · exact fun hmem' => List.mem_filter.mpr ⟨hmem', decide_eq_true ⟨v, u, rfl, h.symm⟩⟩
  have hc : H.Connected := hiso.connected_iff.mp (connected_pathGraph.mpr (by omega))
  have hpos : 1 ≤ fs.length := by
    by_contra! hp'
    have hnil : fs = [] := List.length_eq_zero_iff.mp (by omega)
    have hadj := (hiso.map_adj_iff (v := ⟨0, by omega⟩) (w := ⟨1, by omega⟩)).mpr
      (pathGraph_adj.mpr (.inl rfl))
    change H.Adj (e ⟨0, _⟩) (e ⟨1, _⟩) at hadj
    rw [← hg] at hadj
    simp [edgeGraph, hnil] at hadj
  refine ⟨fs, List.filter_sublist, hpos, hg ▸ hc, ?_⟩
  rw [hg]
  obtain ⟨k, G, ⟨iso⟩⟩ := pathGraph_isLineGraph n
  exact ⟨k, G, ⟨hiso.symm.trans iso⟩⟩

/-! ### Graph of a directed path instance -/

/-- Space for one selector and one vertex of its terminal link. -/
private def width (n : ℕ) : ℕ := 6 * (n + 1) + 2

/-- The label of local vertex `r` in selector `k`. Labels zero and one are the leaves. -/
private def label (n k r : ℕ) : ℕ := 2 + width n * k + r

/-- The graph has two selectors for each directed vertex. -/
private def order (n : ℕ) : ℕ := 2 + width n * (2 * n)

private theorem label_lt {n k r : ℕ} (hk : k < 2 * n) (hr : r < width n) :
    label n k r < order n := by
  have h := Nat.mul_le_mul_left (width n) (show k + 1 ≤ 2 * n by omega)
  simp only [label, order, Nat.mul_add, Nat.mul_one] at *
  omega

private theorem label_inj {n k l r s : ℕ} (hr : r < width n) (hs : s < width n)
    (h : label n k r = label n l s) : k = l ∧ r = s := by
  have hk {a b : ℕ} (hab : a < b) : width n * a + width n ≤ width n * b := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left (width n) (show a + 1 ≤ b by omega)
  have hkl : k = l := by
    rcases lt_trichotomy k l with h' | h' | h'
    · specialize hk h'
      unfold label at h
      omega
    · exact h'
    · specialize hk h'
      unfold label at h
      omega
  subst l
  exact ⟨rfl, by unfold label at h; omega⟩

/-- The extra vertex adjacent to the first terminal of selector `k`. -/
private def bridge (n k : ℕ) : ℕ := label n k (6 * (n + 1) + 1)

/-- A port identified by its selector and the original neighboring vertex. -/
private def pin (n k j : ℕ) : ℕ := label n k (6 * j + 1)

/-- Edges in a selector together with the first half of its terminal link. -/
private def blockEdges (n k : ℕ) : List (ℕ × ℕ) :=
  let b := label n k 0
  selector (n + 1) b ++ [(b, bridge n k)]

/-- The extra terminal links and the arcs from a single directed vertex. -/
private def links (s t n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  (bridge n (2 * v), bridge n (2 * v + 1)) ::
    ((List.range n).filter fun w => decide (v ≠ t ∧ w ≠ s ∧ (v, w) ∈ es)).map
      (fun w => (pin n (2 * v + 1) w, pin n (2 * w) v))

/-- Edges between blocks and at the two leaves. -/
private def wires (s t n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (0, pin n (2 * s) n) :: (1, pin n (2 * t + 1) n) ::
    (List.range n).flatMap (links s t n es)

/-- The graph for directed Hamiltonian paths with specified first and last vertices. -/
private def graphEdges (s t n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (2 * n)).flatMap (blockEdges n) ++ wires s t n es

private theorem links_mem {s t n : ℕ} {es : List (ℕ × ℕ)} {v a b : ℕ} :
    (a, b) ∈ links s t n es v ↔
      (a = bridge n (2 * v) ∧ b = bridge n (2 * v + 1)) ∨
      ∃ w < n, v ≠ t ∧ w ≠ s ∧ (v, w) ∈ es ∧
        a = pin n (2 * v + 1) w ∧ b = pin n (2 * w) v := by
  simp only [links, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  grind

private theorem graphEdges_mem {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ graphEdges s t n es ↔
      (a = 0 ∧ b = pin n (2 * s) n) ∨
      (a = 1 ∧ b = pin n (2 * t + 1) n) ∨
      (∃ k < 2 * n, (a, b) ∈ blockEdges n k) ∨
      ∃ v < n, (a, b) ∈ links s t n es v := by
  simp only [graphEdges, wires, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h)
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr h))

private theorem blockEdges_bounds {n k a b : ℕ} (h : (a, b) ∈ blockEdges n k) :
    ∃ r < width n, ∃ u < width n, a = label n k r ∧ b = label n k u ∧ r ≠ u := by
  simp only [blockEdges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
  rcases h with h | ⟨rfl, rfl⟩
  · have hb := selector_bounds h
    refine ⟨a - label n k 0, by unfold width; omega, b - label n k 0,
      by unfold width; omega, ?_, ?_, ?_⟩
    · unfold label
      unfold label at hb
      omega
    · unfold label
      unfold label at hb
      omega
    · unfold firstSide at hb
      omega
  · exact ⟨0, by simp [width], _, by unfold width; omega, rfl, rfl, by omega⟩

private theorem graphEdges_bounds {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n)
    {a b : ℕ} (h : (a, b) ∈ graphEdges s t n es) : a < order n ∧ b < order n := by
  have hsmall {r : ℕ} (hr : r < n + 1) : 6 * r + 1 < width n := by unfold width; omega
  have hbridge : 6 * (n + 1) + 1 < width n := by unfold width; omega
  have ho : 2 ≤ order n := by unfold order; omega
  rcases graphEdges_mem.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, h⟩ | ⟨v, hv, h⟩
  · exact ⟨by omega, label_lt (by omega) (hsmall (by omega))⟩
  · exact ⟨by omega, label_lt (by omega) (hsmall (by omega))⟩
  · obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds h
    exact ⟨label_lt hk hr, label_lt hk hu⟩
  · rcases links_mem.mp h with ⟨rfl, rfl⟩ | ⟨w, hw, _, _, _, rfl, rfl⟩
    · exact ⟨label_lt (by omega) hbridge, label_lt (by omega) hbridge⟩
    · exact ⟨label_lt (by omega) (hsmall (by omega)), label_lt (by omega) (hsmall (by omega))⟩

private theorem pin_eq_pin {n k l j m : ℕ} (hj : j ≤ n) (hm : m ≤ n) :
    pin n k j = pin n l m ↔ k = l ∧ j = m := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := label_inj (by unfold width; omega) (by unfold width; omega) h
    exact ⟨h₁, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pin_ne_bridge {n k l j : ℕ} (hj : j ≤ n) :
    pin n k j ≠ bridge n l := by
  intro h
  obtain ⟨_, h⟩ := label_inj (by unfold width; omega) (by unfold width; omega) h
  omega

private theorem bridge_eq_bridge {n k l : ℕ} :
    bridge n k = bridge n l ↔ k = l := by
  constructor
  · intro h
    exact (label_inj (by unfold width; omega) (by unfold width; omega) h).1
  · rintro rfl
    rfl

private theorem pin_ge_two (n k j : ℕ) : 2 ≤ pin n k j := by unfold pin label; omega

private theorem bridge_ge_two (n k : ℕ) : 2 ≤ bridge n k := by unfold bridge label; omega

private theorem wires_mem {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ wires s t n es ↔ (a = 0 ∧ b = pin n (2 * s) n) ∨
      (a = 1 ∧ b = pin n (2 * t + 1) n) ∨
      (∃ v < n, a = bridge n (2 * v) ∧ b = bridge n (2 * v + 1)) ∨
      ∃ v < n, ∃ w < n, v ≠ t ∧ w ≠ s ∧
        (v, w) ∈ es ∧ a = pin n (2 * v + 1) w ∧ b = pin n (2 * w) v := by
  simp only [wires, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range, links_mem]
  constructor
  · rintro (h | h | ⟨v, hv, h | ⟨w, hw, h⟩⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨v, hv, h⟩))
    · exact .inr (.inr (.inr ⟨v, hv, w, hw, h⟩))
  · rintro (h | h | ⟨v, hv, h⟩ | ⟨v, hv, w, hw, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨v, hv, .inl h⟩)
    · exact .inr (.inr ⟨v, hv, .inr ⟨w, hw, h⟩⟩)

private theorem wires_unique {s t n : ℕ} {es : List (ℕ × ℕ)} {a b c : ℕ}
    (hb : Adjacent (wires s t n es) a b) (hc : Adjacent (wires s t n es) a c) : b = c := by
  have hlt (x : ℕ) (h : x < n) : x ≤ n := by omega
  have hle : n ≤ n := le_rfl
  simp only [Adjacent, wires_mem] at hb hc
  grind (splits := 30) [pin_eq_pin, pin_ne_bridge, bridge_eq_bridge, pin_ge_two, bridge_ge_two]

private theorem wires_no_reverse {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : (a, b) ∈ wires s t n es) : (b, a) ∉ wires s t n es := by
  have hlt (x : ℕ) (h : x < n) : x ≤ n := by omega
  have hle : n ≤ n := le_rfl
  simp only [wires_mem] at h ⊢
  grind (splits := 30) [pin_eq_pin, pin_ne_bridge, bridge_eq_bridge, pin_ge_two, bridge_ge_two]

private theorem wires_ne {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : (a, b) ∈ wires s t n es) : a ≠ b :=
  fun he => by
    subst b
    exact wires_no_reverse h h

private theorem wires_nodup (s t n : ℕ) (es : List (ℕ × ℕ)) : (wires s t n es).Nodup := by
  rw [wires, List.nodup_cons, List.nodup_cons]
  have h₀ {v : ℕ} {e : ℕ × ℕ} (h : e ∈ links s t n es v) : 2 ≤ e.1 := by
    obtain ⟨a, b⟩ := e
    rcases links_mem.mp h with ⟨rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
    · exact bridge_ge_two _ _
    · exact pin_ge_two _ _ _
  have hp {w : ℕ} (h : w < n) : w ≤ n := by omega
  refine ⟨?_, ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · simp only [List.mem_cons, Prod.mk.injEq, zero_ne_one, false_and, false_or,
      List.mem_flatMap]
    rintro ⟨v, _, h⟩
    have := h₀ h
    omega
  · simp only [List.mem_flatMap]
    rintro ⟨v, _, h⟩
    have := h₀ h
    omega
  · intro v _
    rw [links, List.nodup_cons]
    refine ⟨?_, (List.nodup_range.filter _).map_on ?_⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq]
      rintro ⟨w, hw, h, _⟩
      exact pin_ne_bridge (hp hw.1) h
    · intro a ha b hb h
      simp only [List.mem_filter, List.mem_range] at ha hb
      exact (pin_eq_pin (hp ha.1) (hp hb.1)).mp (congrArg Prod.fst h) |>.2
  · apply List.nodup_range.pairwise_of_forall_ne
    intro v hv w hw hne
    apply List.disjoint_left.mpr
    rintro ⟨a, b⟩ ha hb
    rw [links_mem] at ha hb
    grind [pin_eq_pin, pin_ne_bridge, bridge_eq_bridge]

private theorem label_ge_two (n k r : ℕ) : 2 ≤ label n k r := by unfold label; omega

private theorem bridge_slot_lt (n : ℕ) : 6 * (n + 1) + 1 < width n := by
  unfold width
  omega

private theorem pin_slot_lt {n j : ℕ} (hj : j ≤ n) : 6 * j + 1 < width n := by
  unfold width
  omega

private theorem wires_separate {s t n : ℕ} {es : List (ℕ × ℕ)} {k r u : ℕ} (hr : r < width n)
    (hu : u < width n) : ¬ Adjacent (wires s t n es) (label n k r) (label n k u) := by
  have ht (v : ℕ) (h : v < n) : 6 * v + 1 < width n := pin_slot_lt (by omega)
  have hb := bridge_slot_lt n
  have hpin := pin_slot_lt (n := n) (j := n) le_rfl
  simp only [Adjacent, wires_mem, pin, bridge]
  grind [label_inj, label_ge_two]

private theorem graphEdges_adj {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    Adjacent (graphEdges s t n es) a b ↔
      (∃ k < 2 * n, Adjacent (blockEdges n k) a b) ∨ Adjacent (wires s t n es) a b := by
  simp only [Adjacent, graphEdges, List.mem_append, List.mem_flatMap, List.mem_range]
  grind

private theorem blockEdges_sides {n k a b : ℕ} (h : (a, b) ∈ blockEdges n k) :
    (a < bridge n k ∧ firstSide (label n k 0) a) ∧
      ¬(b < bridge n k ∧ firstSide (label n k 0) b) := by
  simp only [blockEdges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
  rcases h with h | ⟨rfl, rfl⟩
  · have hb := selector_bounds h
    refine ⟨⟨?_, hb.2.2.1⟩, fun h => hb.2.2.2.1 h.2⟩
    unfold bridge label at *
    omega
  · unfold bridge label firstSide
    omega

private theorem blockEdges_nodup (n k : ℕ) : (blockEdges n k).Nodup := by
  rw [blockEdges, List.nodup_append]
  refine ⟨selector_nodup _ _, by simp, ?_⟩
  rintro ⟨a, b⟩ hb _ hc rfl
  simp only [List.mem_singleton, Prod.mk.injEq] at hc
  have h := (selector_bounds hb).2.1.2
  simp only [hc.2, bridge, label] at h
  omega

private theorem graphEdges_nodup (s t n : ℕ) (es : List (ℕ × ℕ)) :
    (graphEdges s t n es).Nodup := by
  rw [graphEdges, List.nodup_append]
  refine ⟨List.nodup_flatMap.mpr ⟨fun k _ => blockEdges_nodup n k, ?_⟩,
    wires_nodup s t n es, ?_⟩
  · apply List.nodup_range.pairwise_of_forall_ne
    intro k _ l _ hkl
    apply List.disjoint_left.mpr
    rintro ⟨a, b⟩ ha hb
    obtain ⟨r, hr, _, _, ha', _, _⟩ := blockEdges_bounds ha
    obtain ⟨t, ht, _, _, hb', _, _⟩ := blockEdges_bounds hb
    exact hkl (label_inj hr ht (ha'.symm.trans hb')).1
  · rintro ⟨a, b⟩ ha _ hb rfl
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ha
    obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds hk
    exact wires_separate hr hu (.inl hb)

private theorem graphEdges_no_reverse {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : (a, b) ∈ graphEdges s t n es) : (b, a) ∉ graphEdges s t n es := by
  intro ha
  simp only [graphEdges, List.mem_append, List.mem_flatMap] at h ha
  rcases h with ⟨k, hk, h⟩ | h
  · obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds h
    rcases ha with ⟨k', hk', ha⟩ | ha
    · obtain ⟨u', hu', _, _, hl, _, _⟩ := blockEdges_bounds ha
      obtain rfl := (label_inj hu hu' hl).1
      exact (blockEdges_sides h).2 (blockEdges_sides ha).1
    · exact wires_separate hr hu (.inr ha)
  · rcases ha with ⟨k, hk, ha⟩ | ha
    · obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds ha
      exact wires_separate hr hu (.inr h)
    · exact wires_no_reverse h ha

private theorem block_adj_bounds {n k a b : ℕ} (h : Adjacent (blockEdges n k) a b) :
    ∃ r < width n, ∃ u < width n, a = label n k r ∧ b = label n k u := by
  rcases h with ha | hb
  · obtain ⟨r, hr, u, hu, h₁, h₂, _⟩ := blockEdges_bounds ha
    exact ⟨r, hr, u, hu, h₁, h₂⟩
  · obtain ⟨u, hu, r, hr, h₂, h₁, _⟩ := blockEdges_bounds hb
    exact ⟨r, hr, u, hu, h₁, h₂⟩

private theorem block_adj_sides {n k a b : ℕ} (h : Adjacent (blockEdges n k) a b) :
    (a < bridge n k ∧ firstSide (label n k 0) a) ↔
      ¬ (b < bridge n k ∧ firstSide (label n k 0) b) := by
  rcases h with h | h
  · have hh := blockEdges_sides h
    tauto
  · have hh := blockEdges_sides h
    tauto

private theorem graphEdges_triangleFree {s t n : ℕ} {es : List (ℕ × ℕ)} {a b c : ℕ}
    (hab : Adjacent (graphEdges s t n es) a b) (hac : Adjacent (graphEdges s t n es) a c)
    (hbc : Adjacent (graphEdges s t n es) b c) : False := by
  have hne {x y : ℕ} (h : Adjacent (graphEdges s t n es) x y) : x ≠ y := by
    rintro rfl
    exact graphEdges_no_reverse (h.elim id id) (h.elim id id)
  have two_blocks {x y z : ℕ} {k l : ℕ} (hx : Adjacent (blockEdges n k) x y)
      (hy : Adjacent (blockEdges n l) x z) : k = l := by
    obtain ⟨r, hr, _, _, h₁, _⟩ := block_adj_bounds hx
    obtain ⟨r', hr', _, _, h₂, _⟩ := block_adj_bounds hy
    exact (label_inj hr hr' (h₁.symm.trans h₂)).1
  have impossible {x y z : ℕ} {k l : ℕ} (hx : Adjacent (blockEdges n k) x y)
      (hy : Adjacent (blockEdges n l) x z) (hz : Adjacent (wires s t n es) y z) : False := by
    obtain rfl := two_blocks hx hy
    obtain ⟨_, _, r, hr, _, rfl⟩ := block_adj_bounds hx
    obtain ⟨_, _, u, hu, _, rfl⟩ := block_adj_bounds hy
    exact wires_separate hr hu hz
  rcases graphEdges_adj.mp hab with ⟨k, _, h₁⟩ | h₁
  · rcases graphEdges_adj.mp hac with ⟨l, _, h₂⟩ | h₂
    · rcases graphEdges_adj.mp hbc with ⟨j, _, h₃⟩ | h₃
      · obtain rfl := two_blocks h₁ h₂
        obtain rfl := two_blocks h₁.symm h₃
        have h₁' := block_adj_sides h₁
        have h₂' := block_adj_sides h₂
        have h₃' := block_adj_sides h₃
        tauto
      · exact impossible h₁ h₂ h₃
    · rcases graphEdges_adj.mp hbc with ⟨l, _, h₃⟩ | h₃
      · exact impossible h₁.symm h₃ h₂
      · exact hne hab (wires_unique h₂.symm h₃.symm)
  · rcases graphEdges_adj.mp hac with ⟨k, _, h₂⟩ | h₂
    · rcases graphEdges_adj.mp hbc with ⟨l, _, h₃⟩ | h₃
      · exact impossible h₂.symm h₃.symm h₁
      · exact hne hac (wires_unique h₁.symm h₃)
    · exact hne hbc (wires_unique h₁ h₂)

/-- A list covering all neighbors inside a block. -/
private def blockNeighbors (n k a : ℕ) : List ℕ :=
  let base := label n k 0
  if a = bridge n k then [base] else
    selectorNeighbors (n + 1) base a ++ if a = base then [bridge n k] else []

private theorem bridge_ne_root (n k : ℕ) : bridge n k ≠ label n k 0 := by
  unfold bridge label
  omega

private theorem blockNeighbors_cover {n k a b : ℕ} (h : Adjacent (blockEdges n k) a b) :
    b ∈ blockNeighbors n k a := by
  classical
  simp only [Adjacent, blockEdges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
  rcases h with (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)
  · have hb := (selector_bounds h).1.2
    have he : a ≠ bridge n k := by unfold bridge label at *; omega
    simp [blockNeighbors, he, (selectorNeighbors_of_mem h).1]
  · simp [blockNeighbors, (bridge_ne_root n k).symm]
  · have hb := (selector_bounds h).2.1.2
    have he : a ≠ bridge n k := by unfold bridge label at *; omega
    simp [blockNeighbors, he, (selectorNeighbors_of_mem h).2]
  · simp [blockNeighbors]

private theorem blockNeighbors_length (n k a : ℕ) : (blockNeighbors n k a).length ≤ 3 := by
  unfold blockNeighbors
  dsimp only
  split
  · simp
  split
  · next h =>
    rw [h, List.length_append, selectorNeighbors_term _ _ (by omega)]
    rfl
  · simpa using selectorNeighbors_length (n + 1) (label n k 0) a

private theorem wires_endpoint {s t n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : Adjacent (wires s t n es) a b) :
    a < 2 ∨ (∃ k, a = bridge n k) ∨ ∃ k j, j ≤ n ∧ a = pin n k j := by
  simp only [Adjacent, wires_mem] at h
  grind

private theorem blockNeighbors_length_of_wire {s t n k r b : ℕ} {es : List (ℕ × ℕ)}
    (hr : r < width n) (h : Adjacent (wires s t n es) (label n k r) b) :
    (blockNeighbors n k (label n k r)).length ≤ 2 := by
  rcases wires_endpoint h with h | ⟨l, hl⟩ | ⟨l, j, hj, hl⟩
  · have := label_ge_two n k r
    omega
  · obtain ⟨rfl, rfl⟩ := label_inj hr (bridge_slot_lt n) hl
    simp [blockNeighbors, bridge]
  · obtain ⟨rfl, rfl⟩ := label_inj hr (pin_slot_lt hj) hl
    have hne : pin n k j ≠ label n k 0 := by unfold pin label; omega
    have hport : pin n k j = port (label n k 0) j := by simp [pin, port, label, Nat.add_assoc]
    change (blockNeighbors n k (pin n k j)).length ≤ 2
    simp only [blockNeighbors, pin_ne_bridge hj, hne, ite_false, List.append_nil]
    rw [hport, selectorNeighbors_port _ _ _ (by omega)]

private theorem graphEdges_cover {s t n a : ℕ} {es : List (ℕ × ℕ)} :
    ∃ vs : List ℕ, vs.length ≤ 3 ∧ ∀ b, Adjacent (graphEdges s t n es) a b → b ∈ vs := by
  classical
  by_cases hin : ∃ k < 2 * n, ∃ b, Adjacent (blockEdges n k) a b
  · obtain ⟨k, hk, b, hb⟩ := hin
    obtain ⟨r, hr, _, _, rfl, _⟩ := block_adj_bounds hb
    have hin' {j b' : ℕ} (h : Adjacent (blockEdges n j) (label n k r) b') :
        b' ∈ blockNeighbors n k (label n k r) := by
      obtain ⟨u, hu, _, _, he, _⟩ := block_adj_bounds h
      obtain rfl := (label_inj hr hu he).1
      exact blockNeighbors_cover h
    by_cases hout : ∃ b, Adjacent (wires s t n es) (label n k r) b
    · obtain ⟨c, hc⟩ := hout
      refine ⟨c :: blockNeighbors n k (label n k r), ?_, ?_⟩
      · simpa using Nat.succ_le_succ (blockNeighbors_length_of_wire hr hc)
      · intro b' h
        rcases graphEdges_adj.mp h with ⟨j, _, h⟩ | h
        · exact List.mem_cons_of_mem _ (hin' h)
        · exact List.mem_cons.mpr (.inl (wires_unique h hc))
    · refine ⟨blockNeighbors n k (label n k r), blockNeighbors_length _ _ _, ?_⟩
      intro b' h
      rcases graphEdges_adj.mp h with ⟨j, _, h⟩ | h
      · exact hin' h
      · exact (hout ⟨b', h⟩).elim
  · by_cases hout : ∃ b, Adjacent (wires s t n es) a b
    · obtain ⟨c, hc⟩ := hout
      refine ⟨[c], by simp, ?_⟩
      intro b h
      rcases graphEdges_adj.mp h with ⟨k, hk, h⟩ | h
      · exact (hin ⟨k, hk, b, h⟩).elim
      · exact List.mem_singleton.mpr (wires_unique h hc)
    · refine ⟨[], by decide, ?_⟩
      intro b h
      rcases graphEdges_adj.mp h with ⟨k, hk, h⟩ | h
      · exact (hin ⟨k, hk, b, h⟩).elim
      · exact (hout ⟨b, h⟩).elim

private theorem graphEdges_wellFormed {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    WellFormed (order n, graphEdges s t n es, 1) := by
  classical
  refine ⟨⟨⟨graphEdges_nodup _ _ _ _, ?_⟩, Nat.zero_lt_one, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := graphEdges_bounds hs ht h
    refine ⟨ha, hb, ?_, graphEdges_no_reverse h⟩
    change a ≠ b
    rintro rfl
    exact graphEdges_no_reverse h h
  · simp [graphEdges, wires]; omega
  · intro v
    let G := edgeGraph (order n) (graphEdges s t n es)
    obtain ⟨l, hl, hc⟩ := graphEdges_cover (a := v.val) (s := s) (t := t) (n := n) (es := es)
    let map : G.neighborSet v → l.toFinset := fun w => by
      refine ⟨w.val.val, List.mem_toFinset.mpr (hc w.val ?_)⟩
      exact ((fromRel_adj (fun a b : Fin (order n) => (a.val, b.val) ∈ graphEdges s t n es)
        v w.val).mp w.property).2
    have hinj : Function.Injective map := fun u w h =>
      Subtype.ext (Fin.ext (congrArg Subtype.val h))
    have hcard := Fintype.card_le_of_injective map hinj
    rw [Fintype.card_coe, card_neighborSet_eq_degree] at hcard
    exact hcard.trans ((List.toFinset_card_le l).trans hl)

/-- The part of the spanning path visiting the two selectors of original vertex `v`. -/
private def segment (n v a b : ℕ) : List ℕ :=
  ((traverseTo (n + 1) (label n (2 * v) 0) a).reverse ++
    [bridge n (2 * v), bridge n (2 * v + 1)]) ++
    traverseTo (n + 1) (label n (2 * v + 1) 0) b

private theorem pin_eq_port (n k j : ℕ) : pin n k j = port (label n k 0) j := by
  simp [pin, port, label, Nat.add_assoc]

private theorem segment_head {n v a b : ℕ} (ha : a ≤ n) :
    (segment n v a b).head? = some (pin n (2 * v) a) := by
  simp [segment, List.head?_append, traverseTo_last _ _ _ (Nat.lt_succ_of_le ha), pin_eq_port]

private theorem segment_last {n v a b : ℕ} (hb : b ≤ n) :
    (segment n v a b).getLast? = some (pin n (2 * v + 1) b) := by
  rw [segment, List.getLast?_append, traverseTo_last _ _ _ (Nat.lt_succ_of_le hb)]
  simp [pin_eq_port]

private theorem segment_length (n v a b : ℕ) : (segment n v a b).length = 2 * width n := by
  simp only [segment, List.length_append, List.length_reverse, traverseTo_length,
    List.length_cons, List.length_nil, width]
  omega

private theorem segment_mem {n v a b x : ℕ} :
    x ∈ segment n v a b ↔ label n (2 * v) 0 ≤ x ∧ x < label n (2 * v + 2) 0 := by
  have hlink (k : ℕ) : label n (k + 1) 0 = label n k 0 + width n := by
    simp [label, Nat.mul_add, Nat.add_assoc]
  have hb (k : ℕ) : bridge n k = label n k 0 + 6 * (n + 1) + 1 := by
    simp [bridge, label, Nat.add_assoc]
  simp only [segment, List.mem_append, List.mem_reverse, traverseTo_mem, List.mem_cons,
    List.not_mem_nil, or_false, hb, show 2 * v + 2 = (2 * v + 1) + 1 by omega, hlink]
  unfold width
  omega

private theorem segment_chain {s t n v a b : ℕ} {es : List (ℕ × ℕ)} (hv : v < n) :
    (segment n v a b).IsChain (Adjacent (graphEdges s t n es)) := by
  let E := graphEdges s t n es
  have hsub {k : ℕ} (hk : k < 2 * n) :
      selector (n + 1) (label n k 0) ⊆ E :=
    fun e he => List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨k, List.mem_range.mpr hk, List.mem_append_left _ he⟩)
  have hbridge {k : ℕ} (hk : k < 2 * n) : (label n k 0, bridge n k) ∈ E := by
    obtain hk := List.mem_range.mpr hk
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨k, hk, List.mem_append_right _ (by simp)⟩)
  have hi : ((traverseTo (n + 1) (label n (2 * v) 0) a).reverse).IsChain (Adjacent E) :=
    List.isChain_reverse.mpr ((traverseTo_chain _ _ _).imp
      fun _ _ h => h.symm.mono (hsub (by omega)))
  have ho : (traverseTo (n + 1) (label n (2 * v + 1) 0) b).IsChain (Adjacent E) :=
    (traverseTo_chain _ _ _).imp fun _ _ h => h.mono (hsub (by omega))
  have hm : Adjacent E (bridge n (2 * v)) (bridge n (2 * v + 1)) :=
    .inl (graphEdges_mem.mpr (.inr (.inr (.inr ⟨v, hv, links_mem.mpr (.inl ⟨rfl, rfl⟩)⟩))))
  unfold segment
  apply selector_append (w := label n (2 * v + 1) 0) _ ho _ (traverseTo_head _ _ _)
    (.inr (hbridge (by omega)))
  · exact selector_append (v := label n (2 * v) 0) hi (List.isChain_pair.mpr hm)
      (by simp [traverseTo_head]) rfl (.inl (hbridge (by omega)))
  · simp [List.getLast?_append]

/-- Visits the original vertices in their path order. -/
private def expand (n : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [v], a => segment n v a n
  | v :: w :: p, a => segment n v a w ++ expand n (w :: p) v

private theorem expand_length (n : ℕ) (p : List ℕ) (a : ℕ) :
    (expand n p a).length = 2 * width n * p.length := by
  induction p generalizing a with
  | nil => simp [expand]
  | cons v p ih =>
    cases p with
    | nil => simp [expand, segment_length]
    | cons w p => simp [expand, segment_length, ih, Nat.mul_add, Nat.add_comm]

private theorem expand_mem (n : ℕ) (p : List ℕ) (a x : ℕ) :
    x ∈ expand n p a ↔ ∃ v ∈ p, label n (2 * v) 0 ≤ x ∧ x < label n (2 * v + 2) 0 := by
  induction p generalizing a with
  | nil => simp [expand]
  | cons v p ih =>
    cases p with
    | nil => simp [expand, segment_mem]
    | cons w p =>
      rw [expand, List.mem_append, segment_mem, ih]
      simp only [List.mem_cons]
      grind

private theorem expand_head (n v a : ℕ) (p : List ℕ) (ha : a ≤ n) :
    (expand n (v :: p) a).head? = some (pin n (2 * v) a) := by
  cases p <;> simp [expand, List.head?_append, segment_head ha]

private theorem expand_last (n v a : ℕ) (p : List ℕ) {t : ℕ}
    (h : (v :: p).getLast? = some t) :
    (expand n (v :: p) a).getLast? = some (pin n (2 * t + 1) n) := by
  induction p generalizing v a with
  | nil =>
    obtain rfl := Option.some.inj h
    simpa [expand] using segment_last (n := n) (v := v) (a := a) (b := n) le_rfl
  | cons w p ih =>
    simp only [List.getLast?_cons_cons] at h
    simp [expand, List.getLast?_append, ih _ _ h]

/-- An arc allowed by the prescribed endpoints of the directed path. -/
private def allowed (s t n : ℕ) (es : List (ℕ × ℕ)) (v w : ℕ) : Prop :=
  Cslib.Complexity.Path.arc n es v w ∧ v ≠ t ∧ w ≠ s

private theorem expand_chain {s t n : ℕ} {es : List (ℕ × ℕ)} (v a : ℕ) (p : List ℕ)
    (hv : v < n) (hc : (v :: p).IsChain (allowed s t n es)) :
    (expand n (v :: p) a).IsChain (Adjacent (graphEdges s t n es)) := by
  induction p generalizing v a with
  | nil => exact segment_chain hv
  | cons w p ih =>
    obtain ⟨h, hc'⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨⟨he, _, hw⟩, ht, hs⟩ := h
    rw [expand]
    refine selector_append (segment_chain hv) (ih _ _ hw hc')
      (segment_last (Nat.le_of_lt hw)) (expand_head n w v p (Nat.le_of_lt hv)) ?_
    exact .inl (graphEdges_mem.mpr (.inr (.inr
      (.inr ⟨v, hv, links_mem.mpr (.inr ⟨w, hw, ht, hs, he, rfl, rfl⟩)⟩))))

private theorem isHamPath_allowed {s t n : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hp : IsHamPath n es s t p) : p.IsChain (allowed s t n es) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  obtain ⟨hd, _, _, hs, ht, hc⟩ := hp
  have hh : p[0]'(by omega) = s := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hs
    exact Option.some.inj hs
  have hl : p[p.length - 1]'(by omega) = t := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ht
    exact Option.some.inj ht
  refine ⟨(List.isChain_iff_getElem.mp hc) j hj, ?_, ?_⟩
  · intro he
    have := (hd.getElem_inj_iff).mp (he.trans hl.symm)
    omega
  · intro he
    have := (hd.getElem_inj_iff).mp (he.trans hh.symm)
    omega

private theorem label_block_cover {n x : ℕ} (h₂ : 2 ≤ x) (hx : x < order n) :
    ∃ v < n, label n (2 * v) 0 ≤ x ∧ x < label n (2 * v + 2) 0 := by
  let d := 2 * width n
  have hd : 0 < d := by unfold d width; omega
  let v := (x - 2) / d
  have hv : d * v ≤ x - 2 := Nat.mul_div_le _ _
  have hv' : x - 2 < d * (v + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have hrem := Nat.mod_lt (x - 2) hd
    have he := Nat.mod_add_div (x - 2) d
    change _ + d * v = _ at he
    omega
  have hbound : x - 2 < d * n := by
    unfold d order at *
    rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hx
    omega
  have hnv : v < n := by
    by_contra! he
    exact (not_le_of_gt hbound) ((Nat.mul_le_mul_left d he).trans hv)
  refine ⟨v, hnv, ?_, ?_⟩
  · unfold label
    rw [← Nat.mul_assoc, Nat.mul_comm (width n) 2]
    change 2 + d * v + 0 ≤ x
    omega
  · unfold label
    rw [show 2 * v + 2 = 2 * (v + 1) by omega, ← Nat.mul_assoc, Nat.mul_comm (width n) 2]
    change x < 2 + d * (v + 1) + 0
    omega

private theorem graphEdges_feasible_of_hamPath {s t n : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hp : IsHamPath n es s t p) :
    ConnectedEdgeSubgraphFeasible (order n, graphEdges s t n es, 1) := by
  obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hp.2.2.2.1
  have hvol : ∀ v < n, v ∈ s :: q := fun v hv => mem_of_isHamPath hp hv
  have hs : s < n := hp.2.2.1 s (by simp)
  let path := ([0] ++ expand n (s :: q) n) ++ [1]
  have hl : path.length = order n := by
    simp only [path, List.length_append, List.length_singleton, expand_length, hp.2.1, order]
    rw [Nat.mul_assoc, Nat.mul_left_comm 2 (width n)]
    omega
  have hmem : List.range (order n) ⊆ path := by
    intro x hx
    have hx' := List.mem_range.mp hx
    by_cases h : x < 2
    · have : x = 0 ∨ x = 1 := by omega
      rcases this with rfl | rfl <;> simp [path]
    · obtain ⟨v, hv, he⟩ := label_block_cover (by omega) hx'
      exact List.mem_append_left _ (List.mem_append_right _
        (expand_mem _ _ _ _ |>.mpr ⟨v, hvol v hv, he⟩))
  have hperm : path.Perm (List.range (order n)) :=
    ((List.nodup_range.subperm hmem).perm_of_length_le (by simp [hl])).symm
  apply feasible_of_chain (by unfold order; omega) hperm
  have hh := expand_head n s n q le_rfl
  have ht := expand_last n s n q hp.2.2.2.2.1
  have ha := expand_chain s n q hs (isHamPath_allowed hp)
  refine selector_append (selector_append (List.isChain_singleton _) ha rfl hh ?_)
    (List.isChain_singleton _) (by rw [List.getLast?_append, ht]; rfl) rfl ?_
  · exact .inl (graphEdges_mem.mpr (.inl ⟨rfl, rfl⟩))
  · exact .inr (graphEdges_mem.mpr (.inr (.inl ⟨rfl, rfl⟩)))

/-! ### Counting edges at each selector -/

/-- The signed weight of a vertex in a selector, and zero outside it. -/
private def weight (b m v : ℕ) : ℤ :=
  if b ≤ v ∧ v < b + 6 * m + 1 then
    if firstSide b v then 1 else -1
  else 0

private theorem weight_sum (b m L : ℕ) (hL : b + 6 * m + 1 ≤ L) :
    ((List.range L).map (weight b m)).sum = 1 := by
  let g (i : ℕ) : ℤ := if i % 6 < 3 then 1 else -1
  have hperiod (k : ℕ) : ∑ i ∈ Finset.range (6 * k), g i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hf (i : ℕ) : g (6 * k + i) = g i := by
        unfold g
        rw [show (6 * k + i) % 6 = i % 6 by omega]
      simp only [hf]
      decide
  have hmid : ∑ i ∈ Finset.range (6 * m + 1), weight b m (b + i) = 1 := by
    have he (i : ℕ) (hi : i ∈ Finset.range (6 * m + 1)) : weight b m (b + i) = g i := by
      have hi' := Finset.mem_range.mp hi
      simp [weight, firstSide, g, show b + i < b + 6 * m + 1 by omega]
    rw [Finset.sum_congr rfl he, Finset.sum_range_succ, hperiod]
    simp
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have he : L = (b + (6 * m + 1)) + (L - (b + (6 * m + 1))) := by omega
  rw [he, Finset.sum_range_add, Finset.sum_range_add, hmid]
  have hzero : ∑ i ∈ Finset.range b, weight b m i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [weight, show ¬ b ≤ i by omega]
  have htail : ∑ i ∈ Finset.range (L - (b + (6 * m + 1))),
      weight b m (b + (6 * m + 1) + i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [weight, show ¬ b + (6 * m + 1) + i < b + 6 * m + 1 by omega]
  rw [hzero, htail]
  decide

private theorem walk_weight {V : Type*} {G : _root_.SimpleGraph V} {a b : V}
    (p : G.Walk a b) (w : V → ℤ) :
    (p.darts.map (fun d => w d.fst + w d.snd)).sum =
      2 * (p.support.map w).sum - w a - w b := by
  induction p with
  | nil => simp; omega
  | @cons u v z h p ih =>
    simp only [Walk.darts_cons, Walk.support_cons, List.map_cons, List.sum_cons] at *
    omega

private theorem sum_indicators {α : Type*} (l : List α) (f : α → ℤ)
    (hf : ∀ x ∈ l, f x = 0 ∨ f x = 1) :
    (l.map f).sum = ((l.filter fun x => decide (f x = 1)).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases hf a (by simp) with h | h <;>
      simp [h, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), add_comm]

private theorem small_cut_of_weight {n : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {s t : Fin n} (p : G.Walk s t) (hp : p.IsPath)
    (hall : ∀ {a b}, G.Adj a b → p.toSubgraph.Adj a b)
    (w : Fin n → ℤ) (hs : w s = 0) (ht : w t = 0) (hz : (p.support.map w).sum = 1)
    (hw : ∀ {a b}, G.Adj a b → w a + w b = 0 ∨ w a + w b = 1) :
    ∃ cut : Finset (Sym2 (Fin n)), cut.card = 2 ∧
      ∀ {a b}, G.Adj a b → w a + w b = 1 → s(a, b) ∈ cut := by
  classical
  let f (d : G.Dart) : ℤ := w d.fst + w d.snd
  let l := p.darts.filter fun d => decide (f d = 1)
  have hl : l.length = 2 := by
    have hsum := sum_indicators p.darts f (fun d _ => hw d.adj)
    change (p.darts.map (fun d => w d.fst + w d.snd)).sum = (l.length : ℤ) at hsum
    rw [walk_weight, hz, hs, ht] at hsum
    omega
  have hsub : (l.map Dart.edge).Sublist p.edges := List.filter_sublist.map _
  have hn := hp.isTrail.edges_nodup.sublist hsub
  refine ⟨(l.map Dart.edge).toFinset, by simpa [List.toFinset_card_of_nodup hn] using hl, ?_⟩
  intro a b hab hw1
  have hm := (p.adj_toSubgraph_iff_mem_edges).mp (hall hab)
  obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
  apply List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, ?_, he⟩)
  refine List.mem_filter.mpr ⟨hd, decide_eq_true ?_⟩
  have hh : s(d.fst, d.snd) = s(a, b) := he
  rcases Sym2.eq_iff.mp hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simpa only [f, h₁, h₂] using hw1
  · simpa only [f, h₁, h₂, add_comm] using hw1

private theorem weight_slot (n k l r : ℕ) (hr : r < width n) :
    weight (label n k 0) (n + 1) (label n l r) =
      if l = k ∧ r < 6 * (n + 1) + 1 then (if r % 6 < 3 then 1 else -1) else 0 := by
  by_cases hl : l = k
  · subst l
    by_cases h : r < 6 * (n + 1) + 1 <;>
      simp [weight, label, firstSide, h, Nat.add_assoc,
        show 2 + (width n * k + r) - (2 + width n * k) = r by omega]
  · have he : ¬ (label n k 0 ≤ label n l r ∧
        label n l r < label n k 0 + 6 * (n + 1) + 1) := by
      intro h
      let t := label n l r - label n k 0
      have h' : label n l r = label n k t := by
        unfold t
        unfold label at h ⊢
        omega
      have ht : t < width n := by unfold t width; unfold label at h ⊢; omega
      exact hl (label_inj hr ht h').1
    simp only [weight, he, hl, false_and, ite_false]

private theorem weight_leaf (n k a : ℕ) (ha : a < 2) :
    weight (label n k 0) (n + 1) a = 0 := by
  have := label_ge_two n k 0
  simp [weight, show ¬label n k 0 ≤ a by omega]

private theorem weight_pin (n k l j : ℕ) (hj : j ≤ n) :
    weight (label n k 0) (n + 1) (pin n l j) = if l = k then 1 else 0 := by
  rw [pin, weight_slot _ _ _ _ (pin_slot_lt hj)]
  simp [show 6 * j + 1 < 6 * (n + 1) + 1 by omega]

private theorem weight_bridge (n k l : ℕ) :
    weight (label n k 0) (n + 1) (bridge n l) = 0 := by
  rw [bridge, weight_slot _ _ _ _ (bridge_slot_lt n)]
  simp

private theorem weight_root (n k l : ℕ) :
    weight (label n k 0) (n + 1) (label n l 0) = if l = k then 1 else 0 := by
  rw [weight_slot _ _ _ _ (by unfold width; omega)]
  simp

private theorem weight_graphEdges {s t n k : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (h : Adjacent (graphEdges s t n es) a b) :
    let w := weight (label n k 0) (n + 1)
    w a + w b = 0 ∨ w a + w b = 1 := by
  let w := weight (label n k 0) (n + 1)
  change w a + w b = 0 ∨ w a + w b = 1
  suffices hh : ∀ {a b}, (a, b) ∈ graphEdges s t n es → w a + w b = 0 ∨ w a + w b = 1 by
    exact h.elim hh fun h => by simpa [add_comm] using hh h
  intro a b h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp h
    simp only [blockEdges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha
    rcases ha with ha | ⟨rfl, rfl⟩
    · have hb := selector_bounds ha
      by_cases hkl : l = k
      · subst l
        left
        have h₁ : label n k 0 ≤ a ∧ a < label n k 0 + 6 * (n + 1) + 1 := hb.1
        have h₂ : label n k 0 ≤ b ∧ b < label n k 0 + 6 * (n + 1) + 1 := hb.2.1
        simp [w, weight, h₁, h₂, hb.2.2.1, hb.2.2.2.1]
      · obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds (List.mem_append_left _ ha)
        simp [w, weight_slot _ _ _ _ hr, weight_slot _ _ _ _ hu, hkl]
    · simp only [w, weight_root, weight_bridge, add_zero]
      split <;> simp
  · rcases wires_mem.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, u, hu, _, _, _, rfl, rfl⟩
    · simp only [w, weight_leaf n k 0 (by decide), weight_pin _ _ _ _ le_rfl, zero_add]
      split <;> simp
    · simp only [w, weight_leaf n k 1 (by decide), weight_pin _ _ _ _ le_rfl, zero_add]
      split <;> simp
    · simp [w, weight_bridge]
    · simp only [w, weight_pin _ _ _ _ (Nat.le_of_lt hu),
        weight_pin _ _ _ _ (Nat.le_of_lt hv)]
      split_ifs <;> omega

/-! ### Recovering the directed Hamiltonian path -/

private theorem adj_edgeGraph {n : ℕ} {es : List (ℕ × ℕ)} {a b : Fin n} :
    (edgeGraph n es).Adj a b ↔ a ≠ b ∧ Adjacent es a.val b.val :=
  fromRel_adj (fun x y : Fin n => (x.val, y.val) ∈ es) a b

private theorem ncard_le_one_of_unique {V : Type*} [Finite V] {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, x = y) : S.ncard ≤ 1 := by
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    have hsub : S ⊆ {x} := fun y hy => Set.mem_singleton_iff.mpr (h y hy x hx)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · simp [Set.not_nonempty_iff_eq_empty.mp hS]

private theorem leaf_degree {s t n : ℕ} {es f : List (ℕ × ℕ)}
    (hsub : f ⊆ graphEdges s t n es) {a : Fin (order n)} (ha : a.val < 2) :
    ((edgeGraph (order n) f).neighborSet a).ncard ≤ 1 := by
  apply ncard_le_one_of_unique
  have hwire {b : Fin (order n)} (hb : (edgeGraph (order n) f).Adj a b) :
      Adjacent (wires s t n es) a.val b.val := by
    rcases graphEdges_adj.mp (((adj_edgeGraph.mp hb).2).mono hsub) with ⟨k, hk, h⟩ | h
    · obtain ⟨r, _, _, _, he, _⟩ := block_adj_bounds h
      have := label_ge_two n k r
      omega
    · exact h
  exact fun b hb c hc => Fin.ext (wires_unique (hwire hb) (hwire hc))

private theorem internal_degree {N : ℕ} {G : _root_.SimpleGraph (Fin N)} {a b v : Fin N}
    (p : G.Walk a b) (hp : p.IsPath) (hv : v ∈ p.support) (ha : v ≠ a) (hb : v ≠ b) :
    2 ≤ (G.neighborSet v).ncard := by
  obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hi0 : i ≠ 0 := by rintro rfl; simp_all
  have hi' : i < p.length := by
    apply lt_of_le_of_ne hi
    rintro rfl
    simp_all
  have hsub : p.toSubgraph.neighborSet v ⊆ G.neighborSet v :=
    fun _ h => p.toSubgraph.adj_sub h
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← he, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi'] at hle
  simpa only [he] using hle

private theorem bridge_adj_forced {s t n k : ℕ} {es f : List (ℕ × ℕ)}
    (hsub : f ⊆ graphEdges s t n es)
    (a b : Fin (order n)) (ha : a.val = bridge n k) (hb : b.val = label n k 0)
    (hd : 2 ≤ ((edgeGraph (order n) f).neighborSet a).ncard) :
    (edgeGraph (order n) f).Adj a b := by
  by_contra h
  have hw {c : Fin (order n)} (hc : (edgeGraph (order n) f).Adj a c) :
      Adjacent (wires s t n es) a.val c.val := by
    rcases graphEdges_adj.mp (((adj_edgeGraph.mp hc).2).mono hsub) with ⟨j, hj, h'⟩ | h'
    · obtain ⟨r, hr, _, _, he, _⟩ := block_adj_bounds h'
      obtain rfl := (label_inj (bridge_slot_lt n) hr (ha.symm.trans he)).1
      have he' := blockNeighbors_cover h'
      have : c = b := Fin.ext (by simpa [blockNeighbors, ha, hb] using he')
      exact (h (this ▸ hc)).elim
    · exact h'
  have hle := ncard_le_one_of_unique
    (S := (edgeGraph (order n) f).neighborSet a)
    (fun c hc d hd => Fin.ext (wires_unique (hw hc) (hw hd)))
  omega

private theorem selector_cut {s t n k : ℕ} {es f : List (ℕ × ℕ)} (hk : k < 2 * n)
    (hsub : f ⊆ graphEdges s t n es)
    (hc : (edgeGraph (order n) f).Connected)
    (hl : MetaMathlibExt.SimpleGraph.IsLineGraph (edgeGraph (order n) f)) :
    let w (a : Fin (order n)) := weight (label n k 0) (n + 1) a.val
    ∃ cut : Finset (Sym2 (Fin (order n))), cut.card = 2 ∧
      (∀ {a b}, (edgeGraph (order n) f).Adj a b → w a + w b = 1 → s(a, b) ∈ cut) ∧
      (∃ a b : Fin (order n), a.val = bridge n k ∧ b.val = label n k 0 ∧ s(a, b) ∈ cut) := by
  classical
  let N := order n
  let G := edgeGraph N f
  let w (a : Fin N) := weight (label n k 0) (n + 1) a.val
  have hn : 2 ≤ N := by unfold N order; omega
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hdeg (v : Fin N) : (G.neighborSet v).ncard ≤ 2 := by
    have hd : G.degree v ≤ 2 := degree_le_two_of_lineGraph (G := G)
      (fun hx hy hz => graphEdges_triangleFree ((adj_edgeGraph.mp hx).2.mono hsub)
        ((adj_edgeGraph.mp hy).2.mono hsub) ((adj_edgeGraph.mp hz).2.mono hsub)) hl v
    rwa [G.ncard_neighborSet v]
  obtain ⟨p, hp, hua, hall⟩ := spanning_of_endpoint_degrees hab hc
    (leaf_degree hsub (a := a) (by change 0 < 2; decide))
    (leaf_degree hsub (a := b) (by change 1 < 2; decide)) hdeg
  have hlim : label n k 0 + 6 * (n + 1) + 1 < N := by
    simpa only [N, bridge, label, Nat.add_zero, Nat.add_assoc] using label_lt hk (bridge_slot_lt n)
  have hperm : (p.support.map Fin.val).Perm (List.range N) := by
    apply (List.perm_ext_iff_of_nodup (hp.support_nodup.map Fin.val_injective)
      List.nodup_range).mpr
    intro u
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨v, _, hv⟩ => hv ▸ v.isLt, fun h => ⟨⟨u, h⟩, hua _, rfl⟩⟩
  have hs : (p.support.map w).sum = 1 := by
    have hh := (hperm.map (weight (label n k 0) (n + 1))).sum_eq
    rw [List.map_map] at hh
    exact hh.trans (weight_sum _ _ _ (Nat.le_of_lt hlim))
  obtain ⟨cut, hct, hcover⟩ := small_cut_of_weight p hp hall w
    (weight_leaf n k 0 (by decide)) (weight_leaf n k 1 (by decide)) hs
    (fun h => weight_graphEdges ((adj_edgeGraph.mp h).2.mono hsub))
  refine ⟨cut, hct, hcover, ?_⟩
  let c : Fin N := ⟨bridge n k, label_lt hk (bridge_slot_lt n)⟩
  let d : Fin N := ⟨label n k 0, label_lt hk (by unfold width; omega)⟩
  have hn₁ : c ≠ a := fun he => by
    have hv := congrArg Fin.val he
    change bridge n k = 0 at hv
    have := bridge_ge_two n k
    omega
  have hn₂ : c ≠ b := fun he => by
    have hv := congrArg Fin.val he
    change bridge n k = 1 at hv
    have := bridge_ge_two n k
    omega
  have hb := bridge_adj_forced hsub c d rfl rfl (internal_degree p hp (hua c) hn₁ hn₂)
  refine ⟨c, d, rfl, rfl, hcover hb ?_⟩
  simp [w, c, d, weight_bridge, weight_root]

/-- The selected directed arcs of the original instance. -/
private def chosen (s t n : ℕ) (es f : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  allowed s t n es u v ∧ Adjacent f (pin n (2 * u + 1) v) (pin n (2 * v) u)

private theorem chosen_unique {s t n k u₁ v₁ u₂ v₂ : ℕ} {es f : List (ℕ × ℕ)}
    (hsub : f ⊆ graphEdges s t n es) (hk : k < 2 * n)
    (hc : (edgeGraph (order n) f).Connected)
    (hl : MetaMathlibExt.SimpleGraph.IsLineGraph (edgeGraph (order n) f))
    (h₁ : chosen s t n es f u₁ v₁) (h₂ : chosen s t n es f u₂ v₂)
    (hk₁ : k = 2 * u₁ + 1 ∨ k = 2 * v₁) (hk₂ : k = 2 * u₂ + 1 ∨ k = 2 * v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  let G := edgeGraph (order n) f
  let w (a : Fin (order n)) := weight (label n k 0) (n + 1) a.val
  let make (u v : ℕ) (hu : u < n) (hv : v < n) :
      Fin (order n) × Fin (order n) :=
    (⟨pin n (2 * u + 1) v, label_lt (by omega) (pin_slot_lt hv.le)⟩,
     ⟨pin n (2 * v) u, label_lt (by omega) (pin_slot_lt hu.le)⟩)
  obtain ⟨S, hS, hall, a, b, ha, hb, hab⟩ := selector_cut hk hsub hc hl
  let e₁ := make u₁ v₁ h₁.1.1.2.1 h₁.1.1.2.2
  let e₂ := make u₂ v₂ h₂.1.1.2.1 h₂.1.1.2.2
  have hmem (u v : ℕ) (h : chosen s t n es f u v) (he : k = 2 * u + 1 ∨ k = 2 * v) :
      let e := make u v h.1.1.2.1 h.1.1.2.2
      s(e.1, e.2) ∈ S := by
    dsimp only
    apply hall (a := _) (b := _)
    · refine adj_edgeGraph.mpr ⟨?_, h.2⟩
      intro he'
      have := (pin_eq_pin h.1.1.2.2.le h.1.1.2.1.le).mp (congrArg Fin.val he')
      omega
    · simp only [make, weight_pin _ _ _ _ h.1.1.2.2.le, weight_pin _ _ _ _ h.1.1.2.1.le]
      split_ifs <;> omega
  have hE₁ : s(e₁.1, e₁.2) ∈ S := hmem _ _ h₁ hk₁
  have hE₂ : s(e₂.1, e₂.2) ∈ S := hmem _ _ h₂ hk₂
  have hne (u v : ℕ) (hu : u < n) (hv : v < n) :
      let e := make u v hu hv
      s(a, b) ≠ s(e.1, e.2) := by
    dsimp only
    intro he
    rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, _⟩
    · exact pin_ne_bridge hv.le ((congrArg Fin.val he).symm.trans ha)
    · exact pin_ne_bridge hu.le ((congrArg Fin.val he).symm.trans ha)
  have he : s(e₁.1, e₁.2) = s(e₂.1, e₂.2) := by
    by_contra hn
    have hlt := Finset.two_lt_card.mpr ⟨s(a, b), hab, s(e₁.1, e₁.2), hE₁, s(e₂.1, e₂.2), hE₂,
      hne _ _ h₁.1.1.2.1 h₁.1.1.2.2, hne _ _ h₂.1.1.2.1 h₂.1.1.2.2, hn⟩
    omega
  rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, _⟩
  · have hp := (pin_eq_pin h₁.1.1.2.2.le h₂.1.1.2.2.le).mp (congrArg Fin.val he)
    exact ⟨by omega, hp.2⟩
  · have hp := (pin_eq_pin h₁.1.1.2.2.le h₂.1.1.2.1.le).mp (congrArg Fin.val he)
    omega

/-- Collapse each pair of selectors and its terminal link to one original vertex. -/
private def project (s t n a : ℕ) : ℕ :=
  if a = 0 then s else if a = 1 then t else ((a - 2) / width n) / 2

private theorem project_label (s t n k r : ℕ) (hr : r < width n) :
    project s t n (label n k r) = k / 2 := by
  have hb := label_ge_two n k r
  have hw : 0 < width n := by unfold width; omega
  have he : label n k r - 2 = width n * k + r := by unfold label; omega
  simp only [project, show label n k r ≠ 0 by omega, show label n k r ≠ 1 by omega,
    ite_false, he]
  rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem project_pin (s t n k j : ℕ) (hj : j ≤ n) :
    project s t n (pin n k j) = k / 2 :=
  project_label _ _ _ _ _ (pin_slot_lt hj)

private theorem project_bridge (s t n k : ℕ) :
    project s t n (bridge n k) = k / 2 :=
  project_label _ _ _ _ _ (bridge_slot_lt n)

private theorem project_edge {s t n a b : ℕ} {es f : List (ℕ × ℕ)}
    (h : (a, b) ∈ graphEdges s t n es) (hf : Adjacent f a b) :
    let x := project s t n a
    let y := project s t n b
    x = y ∨ chosen s t n es f x y := by
  change project s t n a = project s t n b ∨
    chosen s t n es f (project s t n a) (project s t n b)
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, u, hu, rfl, rfl, _⟩ := blockEdges_bounds h
    left
    rw [project_label _ _ _ _ _ hr, project_label _ _ _ _ _ hu]
  · rcases wires_mem.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, u, hu, ht, hs, he, rfl, rfl⟩
    · left
      rw [project_pin _ _ _ _ _ le_rfl]
      simp [project]
    · left
      rw [project_pin _ _ _ _ _ le_rfl]
      simp [project]; omega
    · left
      rw [project_bridge, project_bridge]
      omega
    · rw [project_pin _ _ _ _ _ hu.le, project_pin _ _ _ _ _ hv.le,
        show (2 * v + 1) / 2 = v by omega, show (2 * u) / 2 = u by omega]
      exact .inr ⟨⟨⟨he, hv, hu⟩, ht, hs⟩, hf⟩

private theorem reach_chain {R : ℕ → ℕ → Prop} {s t : ℕ}
    (h : Relation.ReflTransGen R s t) :
    ∃ p : List ℕ, p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain R := by
  induction h with
  | refl => exact ⟨[s], by simp, rfl, rfl, List.isChain_singleton _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hd, hs, hb, hp⟩ := ih
    by_cases hm : c ∈ p
    · obtain ⟨l, k, rfl⟩ := List.append_of_mem hm
      have hsplit : l ++ c :: k = (l ++ [c]) ++ k := by simp
      rw [hsplit] at hd hs hp
      refine ⟨l ++ [c], hd.of_append_left, ?_, ?_, (List.isChain_append.mp hp).1⟩
      · cases l <;> exact hs
      · rw [List.getLast?_append]
        rfl
    · refine ⟨p ++ [c], List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hm, hd⟩),
        ?_, ?_, ?_⟩
      · rw [List.head?_append, hs]
        rfl
      · rw [List.getLast?_append]
        rfl
      · exact selector_append hp (List.isChain_singleton _) hb rfl hbc

private theorem hamPath_of_chosen_reach {s t n : ℕ} {es f : List (ℕ × ℕ)} (ht : t < n)
    (ha : ∀ v < n, Relation.ReflTransGen (chosen s t n es f) s v)
    (hf : ∀ {a b c}, chosen s t n es f a b → chosen s t n es f a c → b = c) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨p, hd, hps, hpt, hp⟩ := reach_chain (ha t ht)
  have hclosed {a b} (ha : a ∈ p) (hab : chosen s t n es f a b) : b ∈ p := by
    have hat : p.getLast? ≠ some a := by rw [hpt]; simpa using hab.1.2.1.symm
    obtain ⟨c, hc⟩ := exists_pair_infix_right ha hat
    have hac := List.isChain_pair.mp (hp.infix hc)
    exact (hf hab hac) ▸ hc.sublist.subset (by simp)
  have hall (v : ℕ) (hv : v < n) : v ∈ p := by
    have hr := ha v hv
    clear hv
    induction hr with
    | refl =>
      obtain ⟨q, he⟩ := List.head?_eq_some_iff.mp hps
      rw [he]
      simp
    | tail _ h ih => exact hclosed ih h
  have bound (v : ℕ) (hv : v ∈ p) : v < n := by
    by_cases he : p.getLast? = some v
    · exact (Option.some.inj (he.symm.trans hpt)).symm ▸ ht
    · obtain ⟨b, hb⟩ := exists_pair_infix_right hv he
      exact (List.isChain_pair.mp (hp.infix hb)).1.1.2.1
  have hperm := (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
    (fun v => (⟨bound v, hall v⟩ : v ∈ p ↔ v < n).trans List.mem_range.symm)
  exact ⟨p, hd, hperm.length_eq.trans List.length_range, bound, hps, hpt,
    hp.imp fun _ _ h => h.1.1⟩

private theorem hamPath_of_graphEdges_feasible {s t n : ℕ} {es : List (ℕ × ℕ)}
    (ht : t < n)
    (hf : ConnectedEdgeSubgraphFeasible (order n, graphEdges s t n es, 1)) :
    ∃ p, IsHamPath n es s t p := by
  obtain ⟨f, hsub, _, hc, hl⟩ := hf
  let R := chosen s t n es f
  let reach := Relation.ReflTransGen R s
  let G := edgeGraph (order n) f
  have hpred {a b c : ℕ} (hac : R a c) (hbc : R b c) : a = b :=
    (chosen_unique hsub.subset (k := 2 * c) (by have := hac.1.1.2.2; omega) hc hl
      hac hbc (.inr rfl) (.inr rfl)).1
  have hsucc {a b c : ℕ} (hab : R a b) (hac : R a c) : b = c :=
    (chosen_unique hsub.subset (k := 2 * a + 1) (by have := hab.1.1.2.1; omega) hc hl
      hab hac (.inl rfl) (.inl rfl)).2
  have hcongr {x y : ℕ} (hxy : R x y) : reach x ↔ reach y := by
    constructor
    · exact fun h => h.tail hxy
    · intro hr
      cases hr with
      | refl => exact (hxy.1.2.2 rfl).elim
      | tail hr ha => exact hpred ha hxy ▸ hr
  have hadj {a b : Fin (order n)} (h : G.Adj a b) :
      reach (project s t n a.val) ↔ reach (project s t n b.val) := by
    have h₀ := (adj_edgeGraph.mp h).2
    rcases h₀ with h₁ | h₁
    · rcases project_edge (hsub.subset h₁) (.inl h₁) with he | hr
      · rw [he]
      · exact hcongr hr
    · rcases project_edge (hsub.subset h₁) (.inl h₁) with he | hr
      · rw [he]
      · exact (hcongr hr).symm
  refine hamPath_of_chosen_reach (s := s) ht (f := f) ?_ hsucc
  intro v hv
  let a : Fin (order n) := ⟨0, by unfold order; omega⟩
  let b : Fin (order n) := ⟨label n (2 * v) 0, label_lt (by omega) (by unfold width; omega)⟩
  have hwalk := (reachable_iff_reflTransGen (G := G) a b).mp (hc.preconnected a b)
  have h₁ : reach (project s t n a.val) := by
    change reach (project s t n 0)
    simpa [project, reach] using (Relation.ReflTransGen.refl : reach s)
  have propagate (z : Fin (order n)) (hz : Relation.ReflTransGen G.Adj a z) :
      reach (project s t n z.val) := by
    induction hz with
    | refl => exact h₁
    | tail _ h ih => exact (hadj h).mp ih
  have h₂ := propagate b hwalk
  change reach (project s t n (label n (2 * v) 0)) at h₂
  rwa [project_label _ _ _ _ _ (by unfold width; omega), show 2 * v / 2 = v by omega] at h₂

private theorem graph_decision_iff {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    connectedEdgeSubgraphMaxDegreeThreeDec
      (BitstringEncoding.bitEncode
        ((order n, graphEdges s t n es, 1) : EdgeSubgraph.EdgeSubgraphInstance)) = true ↔
      hamPathDec (Cslib.Complexity.Path.encodeP s t n es) = true := by
  simp only [connectedEdgeSubgraphMaxDegreeThreeDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, graphEdges_wellFormed hs ht, true_and, hamPathDec_encodeP]
  exact ⟨hamPath_of_graphEdges_feasible ht,
    fun ⟨p, hp⟩ => graphEdges_feasible_of_hamPath hp⟩

/-! ### Polynomial-time enumeration on unary counters -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polySize polyLengthLe)

/-- A natural number used as a unary loop counter. -/
private def numeral (n : ℕ) : List Bool := List.replicate n false

private theorem polyIdWord : IsPolyTime (id : List Bool → List Bool) := polyDecode polyEncode

private theorem polyOnes : IsPolyTime (fun x : List Bool => List.replicate x.length true) := by
  convert polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) () using 1
  funext x
  induction x <;> simp_all [scan, List.replicate_succ]

private theorem polyCounter {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => numeral (f x).length := by
  simpa [numeral, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem polyBinaryCounter {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeNat (f x).length := by
  have h := (polyAppend (hf.comp polyOnes) (polyConst [false])).comp
    NPComplete.GraphColoring.Transducer.isPolyTime_convF
  convert h.comp polyFirstFrame using 1
  funext x
  simp only [Function.comp_apply]
  change _ = firstFrame (NPComplete.GraphColoring.Transducer.convF (encodeE (f x).length []))
  simp only [GraphColoring.Hardness.convF_encodeE, GraphColoring.Hardness.target,
    List.length_nil, Nat.mul_zero, Nat.add_zero]
  exact (firstFrame_delimit (encodeNat (f x).length)
    (bitEncode ((GraphColoring.Hardness.gad (f x).length [], 3) : List (ℕ × ℕ) × ℕ))).symm

/-- The loop state stores unchanged input, a counter, reserved space, and the output suffix. -/
private def loopState (q : Polynomial ℕ) (x r acc : List Bool) : List Bool :=
  let size := (delimit r ++ x).length
  delimit x ++ delimit r ++ delimit (numeral ((size + 1) * q.eval size)) ++ acc

private theorem polyLoopState (q : Polynomial ℕ) {x r a : List Bool → List Bool}
    (hx : IsPolyTime x) (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime fun s => loopState q (x s) (r s) (a s) := by
  have hsize := (polyPack hr hx).comp (polySize ((Polynomial.X + 1) * q))
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hsize
  unfold loopState
  exact polyAppend (polyAppend (polyAppend (hx.comp polyDelimit) (hr.comp polyDelimit))
    (hsize.comp polyDelimit)) ha

/-- One guarded iteration. The shortening counter pays for the newly prepended output. -/
private def loopStep (q : Polynomial ℕ) (f : List Bool → List Bool)
    (s : List Bool) : List Bool :=
  let x := firstFrame s
  let r := firstFrame (afterFrame s)
  let a := afterFrame (afterFrame (afterFrame s))
  let next := loopState q x r.tail (f (delimit r.tail ++ x) ++ a)
  if r.isEmpty || decide (s.length < next.length) then s else next

private theorem polyLoopStep {f : List Bool → List Bool} (hf : IsPolyTime f)
    (q : Polynomial ℕ) :
    IsPolyTime (loopStep q f) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have hp := hr.comp polyTail
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hb := (polyPack hp polyFirstFrame).comp hf
  have hn := polyLoopState q polyFirstFrame hp (polyAppend hb ha)
  have hcmp := (polyPair polyIdWord hn).comp polyLengthLe
  have hg := IsPolyTime.combine (· || ·) (hr.comp polyIsEmpty) (polyNotB hcmp)
  convert polyIte hg polyIdWord hn using 1
  funext s
  simp [loopStep, Function.comp_apply, ← decide_not]

private theorem loopStep_size (q : Polynomial ℕ) (f : List Bool → List Bool) (s : List Bool) :
    (loopStep q f s).length ≤ s.length := by
  unfold loopStep
  dsimp only
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    exact h.2

private theorem loop_run {q : Polynomial ℕ} {f : List Bool → List Bool}
    (hq : ∀ s, (f s).length ≤ q.eval s.length) (x a : List Bool) (r k : ℕ) (hk : r ≤ k) :
    (loopStep q f)^[k] (loopState q x (numeral r) a) =
      loopState q x [] ((List.range r).flatMap (fun j => f (delimit (numeral j) ++ x)) ++ a) := by
  induction r generalizing a k with
  | zero =>
    simp [numeral, Function.iterate_fixed (f := loopStep q f)
      (x := loopState q x [] a) (by simp [loopStep, loopState])]
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      let input := delimit (numeral r) ++ x
      let y := f input
      have hy : y.length ≤ q.eval input.length := hq input
      have hsize : (delimit (numeral (r + 1)) ++ x).length = input.length + 2 := by
        simp [input, numeral, length_delimit]
        omega
      have hreserve : (input.length + 1) * q.eval input.length + y.length ≤
          (input.length + 2 + 1) * q.eval (input.length + 2) := by
        apply le_trans _ (Nat.mul_le_mul_left _ (TM2Composition.eval_mono q
          (show input.length ≤ input.length + 2 by omega)))
        rw [show input.length + 2 + 1 = (input.length + 1) + 2 by omega,
          Nat.add_mul (input.length + 1) 2, Nat.two_mul]
        omega
      have hnext : (loopState q x (numeral r) (y ++ a)).length ≤
          (loopState q x (numeral (r + 1)) a).length := by
        unfold loopState
        dsimp only
        rw [hsize]
        change (delimit x ++ delimit (numeral r) ++
          delimit (numeral ((input.length + 1) * q.eval input.length)) ++ (y ++ a)).length ≤ _
        simp only [List.length_append, length_delimit, numeral, List.length_replicate]
        omega
      have hstep : loopStep q f (loopState q x (numeral (r + 1)) a) =
          loopState q x (numeral r) (y ++ a) := by
        have htail : (numeral (r + 1)).tail = numeral r := rfl
        have hno : (numeral (r + 1)).isEmpty = false := rfl
        simp only [loopStep, loopState, List.append_assoc, firstFrame_delimit, afterFrame_delimit,
          htail, hno, y, input, Bool.false_or, decide_eq_true_eq]
        have hlt : ¬(loopState q x (numeral (r + 1)) a).length <
            (loopState q x (numeral r) (y ++ a)).length := not_lt_of_ge hnext
        simp only [loopState, List.append_assoc, y, input] at hlt
        simp only [hlt, ite_false]
      rw [Function.iterate_succ_apply, hstep, ih _ _ (by omega), List.range_succ,
        List.flatMap_append]
      simp [y, input, List.append_assoc]

private theorem polyRangeConcat {r f : List Bool → List Bool}
    (hr : IsPolyTime r) (hf : IsPolyTime f) :
    IsPolyTime fun x =>
      (List.range (r x).length).flatMap (fun j => f (delimit (numeral j) ++ x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have hs := polyLoopState q polyIdWord (polyCounter hr) (polyConst [])
  have hi := IsPolyTime.iterate (polyLoopStep hf q) 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (loopStep_size q f s))
  have hp := hs.comp hi |>.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert hp using 1
  funext x
  simp only [Function.comp_apply]
  rw [loop_run hq _ _ _ _ (by simp [length_bitEncode_bits, loopState, numeral]; omega)]
  simp [loopState, List.append_assoc]

/-! ### Arithmetic and lists of edges -/

/-- A number computable in polynomial time in unary. -/
private def Counter (n : List Bool → ℕ) : Prop := IsPolyTime fun x => numeral (n x)

private theorem fixedCount (n : ℕ) : Counter (fun _ => n) := polyConst _

private theorem Counter.pull {n : List Bool → ℕ} (hn : Counter n) {f : List Bool → List Bool}
    (hf : IsPolyTime f) : Counter (fun x => n (f x)) :=
  hf.comp hn

private theorem Counter.add {n m : List Bool → ℕ} (hn : Counter n) (hm : Counter m) :
    Counter (fun x => n x + m x) := by
  unfold Counter numeral at *
  simpa only [List.replicate_add] using polyAppend hn hm

private theorem Counter.binary {n : List Bool → ℕ} (hn : Counter n) :
    IsPolyTime (fun x => bitEncode (n x)) := by
  simpa only [numeral, List.length_replicate, BinaryNatEncoding.bitEncode_nat] using
    polyBinaryCounter hn

private theorem Counter.le {n m : List Bool → ℕ} (hn : Counter n) (hm : Counter m) :
    IsPolyTime (fun x => decide (n x ≤ m x)) := by
  simpa only [Function.comp_def, numeral, List.length_replicate] using
    ((polyPair hm hn).comp polyLengthLe)

private theorem Counter.eq {n m : List Bool → ℕ} (hn : Counter n) (hm : Counter m) :
    IsPolyTime (fun x => decide (n x = m x)) := by
  convert IsPolyTime.combine Bool.and (hn.le hm) (hm.le hn) using 1
  funext x
  simp [le_antisymm_iff]

private theorem Counter.branch {n m : List Bool → ℕ} {g : List Bool → Bool}
    (hg : IsPolyTime g) (hn : Counter n) (hm : Counter m) :
    Counter (fun x => if g x then n x else m x) := by
  unfold Counter at *
  convert polyIte hg hn hm using 1
  funext x
  by_cases h : g x <;> simp [h]

private theorem indexCount : Counter (fun x => (firstFrame x).length) :=
  polyCounter polyFirstFrame

private theorem concatRange {n : List Bool → ℕ} (hn : Counter n)
    (f : List Bool → ℕ → List Bool)
    (hf : IsPolyTime fun x => f (afterFrame x) (firstFrame x).length) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (f x)) := by
  simpa only [afterFrame_delimit, firstFrame_delimit, numeral, List.length_replicate] using
    polyRangeConcat hn hf

private theorem Counter.mul {n m : List Bool → ℕ} (hn : Counter n) (hm : Counter m) :
    Counter (fun x => n x * m x) := by
  have h := concatRange hn (fun x _ => numeral (m x)) (hm.pull polyAfterFrame)
  unfold Counter
  convert h using 1
  funext x
  dsimp only
  induction n x with
  | zero => simp [numeral]
  | succ k ih =>
    rw [Nat.succ_mul, List.range_succ, List.flatMap_append, ← ih]
    simp only [numeral, List.replicate_add, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The canonical encoding of a list of edges can be emitted in polynomial time. -/
private def Emits (es : List Bool → List (ℕ × ℕ)) : Prop := IsPolyTime fun x => bitEncode (es x)

private theorem emitNil : Emits (fun _ => []) := polyConst _

private theorem Emits.cons {es : List Bool → List (ℕ × ℕ)} {a b : List Bool → ℕ}
    (ha : Counter a) (hb : Counter b) (he : Emits es) :
    Emits (fun x => (a x, b x) :: es x) :=
  polyPack (polyPack ha.binary hb.binary) he

private theorem Emits.append {es fs : List Bool → List (ℕ × ℕ)} (he : Emits es) (hf : Emits fs) :
    Emits (fun x => es x ++ fs x) := by
  unfold Emits at *
  convert polyAppend he hf using 1
  funext x
  change ((((es x ++ fs x).map bitEncode).map delimit).flatten) =
    ((es x |>.map bitEncode).map delimit).flatten ++ ((fs x |>.map bitEncode).map delimit).flatten
  simp

private theorem emitRange {n : List Bool → ℕ} (hn : Counter n)
    (f : List Bool → ℕ → List (ℕ × ℕ))
    (hf : Emits fun x => f (afterFrame x) (firstFrame x).length) :
    Emits (fun x => (List.range (n x)).flatMap (f x)) := by
  unfold Emits
  convert concatRange hn (fun x j => bitEncode (f x j)) hf using 1
  funext x
  dsimp only
  induction List.range (n x) with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    change ((((f x a ++ l.flatMap (f x)).map bitEncode).map delimit).flatten) =
      (((f x a).map bitEncode).map delimit).flatten ++
        (((l.flatMap (f x)).map bitEncode).map delimit).flatten
    simp

/-! ### Reading the directed graph -/

/-- Frame the first unary number and leave the rest of the input unchanged. -/
private def frameStep (copy bit : Bool) : Bool × List Bool :=
  if copy then (true, [bit]) else if bit then (false, [true, false]) else (true, [false])

private def frameUnary : List Bool → List Bool := scan frameStep (fun _ => []) false

private theorem frameUnary_eq (n : ℕ) (x : List Bool) :
    frameUnary (List.replicate n true ++ false :: x) = delimit (numeral n) ++ x := by
  have copy : scan frameStep (fun _ => []) true x = x := by
    induction x <;> simp_all [scan, frameStep]
  unfold frameUnary numeral
  induction n with
  | zero => simp [scan, frameStep, copy, delimit]
  | succ n ih => simp [List.replicate_succ, scan, frameStep, ih, delimit]

private def number (x : List Bool) : ℕ := (firstFrame (frameUnary x)).length

private def rest (x : List Bool) : List Bool := afterFrame (frameUnary x)

private theorem countNumber : Counter number :=
  polyCounter ((polyScan frameStep (fun _ => []) false).comp polyFirstFrame)

private theorem polyRest : IsPolyTime rest :=
  (polyScan frameStep (fun _ => []) false).comp polyAfterFrame

/-- The two unary fields of an arc form a single payload. -/
private def arcPayload (e : ℕ × ℕ) : List Bool := delimit (numeral e.1) ++ numeral e.2

private def arcStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [true, true, true, false])
  | false, false => (true, [true, false])
  | true, true => (true, [true, false])
  | true, false => (false, [false])

private def arcFrames : List Bool → List Bool := scan arcStep (fun _ => []) false

private theorem arcFrames_eq (es : List (ℕ × ℕ)) :
    arcFrames (edgeBits es) = ((es.map arcPayload).map delimit).flatten := by
  have right (v : ℕ) (x : List Bool) :
      scan arcStep (fun _ => []) true (List.replicate v true ++ false :: x) =
        delimit (numeral v) ++ arcFrames x := by
    unfold arcFrames numeral
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, arcStep, ih, delimit]
  have pair (u v : ℕ) (x : List Bool) :
      arcFrames (List.replicate u true ++ false :: (List.replicate v true ++ false :: x)) =
        delimit (arcPayload (u, v)) ++ arcFrames x := by
    induction u with
    | zero =>
      change true :: false :: scan arcStep (fun _ => []) true
        (List.replicate v true ++ false :: x) =
          true :: false :: (delimit (numeral v) ++ arcFrames x)
      rw [right]
    | succ u ih =>
      change true :: true :: true :: false :: arcFrames
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: x)) =
        true :: true :: true :: false :: (delimit (arcPayload (u, v)) ++ arcFrames x)
      rw [ih]
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have he : edgeBits ((u, v) :: es) = List.replicate u true ++
        false :: (List.replicate v true ++ false :: edgeBits es) := by simp [edgeBits]
    rw [he, pair, ih]
    rfl

private def readArc (x : List Bool) : ℕ × ℕ := ((firstFrame x).length, (afterFrame x).length)

private def readArcs (x : List Bool) : List (ℕ × ℕ) :=
  ((undelimitBlocks (arcFrames x)).getD []).map readArc

private theorem readArcs_eq (es : List (ℕ × ℕ)) : readArcs (edgeBits es) = es := by
  have he : readArc ∘ arcPayload = id := by
    funext e
    simp [readArc, arcPayload, numeral]
  rw [readArcs, arcFrames_eq, undelimitBlocks_flatten_delimit]
  simp [he]

private def sameArc (c x : List Bool) : Bool :=
  decide ((firstFrame c).length = (firstFrame x).length) &&
    decide ((afterFrame c).length = (afterFrame x).length)

private theorem polyArcMem {a b : List Bool → ℕ} {x : List Bool → List Bool} (ha : Counter a)
    (hb : Counter b) (hx : IsPolyTime x) :
    IsPolyTime fun s => decide ((a s, b s) ∈ readArcs (x s)) := by
  have hrest : Counter (fun y => (afterFrame y).length) := polyCounter polyAfterFrame
  have htest : IsPolyTime fun s => sameArc (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      ((indexCount.pull polyFirstFrame).eq (indexCount.pull polyAfterFrame))
      ((hrest.pull polyFirstFrame).eq (hrest.pull polyAfterFrame))
  have h := polyAnyF (P := sameArc) htest (polyPack ha hb)
    (hx.comp (show IsPolyTime arcFrames from polyScan arcStep (fun _ => []) false))
  convert h using 1
  funext s
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [Function.comp_apply, readArcs, anyF]
  cases undelimitBlocks (arcFrames (x s)) with
  | none => simp
  | some l =>
    simp only [decide_eq_true_eq, Option.getD_some, List.mem_map,
      List.any_eq_true, sameArc, Bool.and_eq_true, firstFrame_delimit, afterFrame_delimit,
      numeral, List.length_replicate, readArc, Prod.mk.injEq]
    grind

/-! ### Emitting the graph -/

private theorem countWidth {n : List Bool → ℕ} (hn : Counter n) :
    Counter (fun x => width (n x)) :=
  ((fixedCount 6).mul (hn.add (fixedCount 1))).add (fixedCount 2)

private theorem countLabel {n k r : List Bool → ℕ} (hn : Counter n) (hk : Counter k)
    (hr : Counter r) : Counter (fun x => label (n x) (k x) (r x)) :=
  ((fixedCount 2).add ((countWidth hn).mul hk)).add hr

private theorem countBridge {n k : List Bool → ℕ} (hn : Counter n) (hk : Counter k) :
    Counter (fun x => bridge (n x) (k x)) :=
  countLabel hn hk (((fixedCount 6).mul (hn.add (fixedCount 1))).add (fixedCount 1))

private theorem countPin {n k j : List Bool → ℕ} (hn : Counter n) (hk : Counter k)
    (hj : Counter j) : Counter (fun x => pin (n x) (k x) (j x)) :=
  countLabel hn hk (((fixedCount 6).mul hj).add (fixedCount 1))

private theorem emitCell {b m j : List Bool → ℕ} (hb : Counter b) (hm : Counter m)
    (hj : Counter j) : Emits fun x => cell (b x) (m x - (j x + 1)) := by
  have h (k : ℕ) := hb.add (fixedCount k)
  have hlast : Counter (fun x => second (b x + 6) (m x - (j x + 1))) := by
    simpa only [second, Nat.sub_eq_zero_iff_le, decide_eq_true_eq] using
      Counter.branch (hm.le (hj.add (fixedCount 1))) (h 6) ((h 6).add (fixedCount 2))
  exact Emits.cons (h 1) (h 3) <| Emits.cons hb (h 4) <| Emits.cons (h 1) (h 4) <|
    Emits.cons (h 2) (h 4) <| Emits.cons hb (h 5) <| Emits.cons (h 2) (h 5) <|
    Emits.cons (h 6) (h 3) <| Emits.cons hlast (h 5) emitNil

private theorem selector_eq_range (m b : ℕ) :
    selector m b =
      (List.range m).flatMap fun j => cell (b + 6 * j) (m - (j + 1)) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [selector, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    congr 2
    funext j
    rw [show b + 6 * (j + 1) = b + 6 + 6 * j by omega]

private theorem emitBlock {n k : List Bool → ℕ} (hn : Counter n) (hk : Counter k) :
    Emits fun x => blockEdges (n x) (k x) := by
  have hb := countLabel hn hk (fixedCount 0)
  have hm := hn.add (fixedCount 1)
  simp only [blockEdges, selector_eq_range]
  apply Emits.append _ (Emits.cons hb (countBridge hn hk) emitNil)
  refine emitRange hm (fun x j =>
    cell (label (n x) (k x) 0 + 6 * j) (n x + 1 - (j + 1))) ?_
  exact emitCell ((hb.pull polyAfterFrame).add ((fixedCount 6).mul indexCount))
    (hm.pull polyAfterFrame) indexCount

private theorem emitIf {g : List Bool → Bool} {a b : List Bool → ℕ} (hg : IsPolyTime g)
    (ha : Counter a) (hb : Counter b) :
    Emits fun x => if g x then [(a x, b x)] else [] := by
  unfold Emits
  convert polyIte hg (Emits.cons ha hb emitNil) emitNil using 1
  funext x
  by_cases h : g x <;> simp [h]

private theorem links_eq_range (s t n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    links s t n es v =
      (bridge n (2 * v), bridge n (2 * v + 1)) ::
      (List.range n).flatMap fun w =>
        if decide (v ≠ t ∧ w ≠ s ∧ (v, w) ∈ es) then
          [(pin n (2 * v + 1) w, pin n (2 * w) v)] else [] := by
  unfold links
  congr 1
  induction List.range n with
  | nil => rfl
  | cons w l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split <;> simp only [List.map_cons, ih, List.singleton_append, List.nil_append]

private theorem emitLinks {s t n v : List Bool → ℕ} {e : List Bool → List Bool}
    (hs : Counter s) (ht : Counter t) (hn : Counter n) (he : IsPolyTime e) (hv : Counter v) :
    Emits fun x => links (s x) (t x) (n x) (readArcs (e x)) (v x) := by
  have hu := (fixedCount 2).mul hv
  have hu' := hu.add (fixedCount 1)
  simp only [links_eq_range]
  apply Emits.cons (countBridge hn hu) (countBridge hn hu')
  refine emitRange hn (fun x w =>
    if decide (v x ≠ t x ∧ w ≠ s x ∧ (v x, w) ∈ readArcs (e x)) then
      [(pin (n x) (2 * v x + 1) w, pin (n x) (2 * w) (v x))] else []) ?_
  have hv' := hv.pull polyAfterFrame
  have hn' := hn.pull polyAfterFrame
  refine emitIf ?_ (countPin hn' (hu'.pull polyAfterFrame) indexCount)
    (countPin hn' ((fixedCount 2).mul indexCount) hv')
  have h₁ := polyNotB (hv'.eq (ht.pull polyAfterFrame))
  have h₂ := polyNotB (indexCount.eq (hs.pull polyAfterFrame))
  have h₃ := polyArcMem hv' indexCount (polyAfterFrame.comp he)
  convert IsPolyTime.combine Bool.and h₁ (IsPolyTime.combine Bool.and h₂ h₃) using 1
  funext x
  simp

private theorem emitGraph {s t n : List Bool → ℕ} {e : List Bool → List Bool}
    (hs : Counter s) (ht : Counter t) (hn : Counter n) (he : IsPolyTime e) :
    Emits fun x => graphEdges (s x) (t x) (n x) (readArcs (e x)) := by
  apply Emits.append
  · exact emitRange ((fixedCount 2).mul hn) (fun x => blockEdges (n x))
      (emitBlock (hn.pull polyAfterFrame) indexCount)
  · apply Emits.cons (fixedCount 0) (countPin hn ((fixedCount 2).mul hs) hn)
    apply Emits.cons (fixedCount 1)
      (countPin hn (((fixedCount 2).mul ht).add (fixedCount 1)) hn)
    exact emitRange hn (fun x => links (s x) (t x) (n x) (readArcs (e x)))
      (emitLinks (hs.pull polyAfterFrame) (ht.pull polyAfterFrame) (hn.pull polyAfterFrame)
        (polyAfterFrame.comp he) indexCount)

/-- Convert the unary path instance to a graph with edge threshold one. -/
private def convertPath (x : List Bool) : List Bool :=
  let s := number x
  let t := number (rest x)
  let n := number (rest (rest x))
  let es := readArcs (rest (rest (rest x)))
  bitEncode ((order n, graphEdges s t n es, 1) : EdgeSubgraph.EdgeSubgraphInstance)

private theorem polyConvertPath : IsPolyTime convertPath := by
  have hr := polyRest.comp polyRest
  have hn := countNumber.pull hr
  have ho := (fixedCount 2).add ((countWidth hn).mul ((fixedCount 2).mul hn))
  have he := emitGraph countNumber (countNumber.pull polyRest) hn (hr.comp polyRest)
  exact polyPack ho.binary (polyPack he (polyConst (bitEncode (1 : ℕ))))

private theorem convertPath_correct {s t n : ℕ} {es : List (ℕ × ℕ)} (hs : s < n) (ht : t < n) :
    hamPathDec (Cslib.Complexity.Path.encodeP s t n es) =
      connectedEdgeSubgraphMaxDegreeThreeDec
        (convertPath (Cslib.Complexity.Path.encodeP s t n es)) := by
  have he : convertPath (Cslib.Complexity.Path.encodeP s t n es) =
      bitEncode ((order n, graphEdges s t n es, 1) : EdgeSubgraph.EdgeSubgraphInstance) := by
    simp only [convertPath, Cslib.Complexity.Path.encodeP, encodeE_eq, rest, number, frameUnary_eq,
      firstFrame_delimit, afterFrame_delimit, numeral, List.length_replicate, readArcs_eq]
  rw [he, Bool.eq_iff_iff]
  exact (graph_decision_iff hs ht).symm

/-- **SAT reduces to CONNECTED EDGE-SUBGRAPH on graphs of maximum degree 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT28], comment; Yannakakis
(1978), Theorem 12, Remark (2). -/
public theorem satDec_polyManyOneRed_connectedEdgeSubgraphMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedEdgeSubgraphMaxDegreeThreeDec := by
  refine ⟨convertPath ∘ reduceHam, isPolyTime_reduceHam.comp polyConvertPath, fun x => ?_⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply]
  unfold reduceHam
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    unfold noHam
    exact convertPath_correct (by decide) (by decide)
  | some φ =>
    unfold toHam
    exact convertPath_correct (Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _))) (Nat.lt_succ_self _)

end MetaMathlibExt.Complexity.NPComplete.ConnectedEdgeSubgraphMaxDegreeThree
