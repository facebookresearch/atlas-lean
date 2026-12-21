/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MathlibExt.Combinatorics.SimpleGraph.SignedStructuralBalance

/-!
# Balance of signed graphs and the parity of cycles

A signing of a simple graph `G` on `V` is a function `σ : Sym2 V → Bool`: an edge `e` of `G` is
negative when `σ e = true` and positive when `σ e = false`. Values of `σ` off the edges of `G`
are never used. The negative edges of a walk `p`, counted with multiplicity, number
`p.edges.countP σ`. An assignment `side : V → Bool` induces `σ` on an edge `s(u, v)` when
`σ s(u, v) = (side u ^^ side v)`.

Main results:

* `SimpleGraph.Walk.even_countP_iff_of_forall_mem_darts`: if `side` induces `σ` on every edge
  of a walk from `u` to `v`, the walk has an even number of negative edges exactly when
  `side u = side v`.
* `SimpleGraph.Walk.even_countP_of_forall_isCycle`: if every cycle has an even number of
  negative edges, so does every closed walk.
* `SimpleGraph.Walk.IsCycle.exists_side_iff_even`: some assignment induces `σ` on every edge of
  a cycle exactly when the cycle has an even number of negative edges.
* `SimpleGraph.exists_side_iff_forall_isCycle_even`: Harary's balance theorem. Some assignment
  induces `σ` on every edge of `G` exactly when every cycle has an even number of negative edges.
* `SimpleGraph.EdgeLabeling.exists_isInducedBy_iff`: the same for an edge labeling and
  `SimpleGraph.EdgeLabeling.IsInducedBy`; the complete-graph triangle form is
  `SimpleGraph.TopEdgeLabeling.isTriangleBalanced_iff_exists_isInducedBy`.
* `SimpleGraph.eq_or_eq_not_of_forall_adj`: on a connected graph, two assignments inducing the
  same signing are equal or complementary.
* `SimpleGraph.isBipartite_iff_forall_isCycle_even`: König's theorem. A graph is bipartite exactly
  when every cycle has even length (Harary's balance theorem with every edge negative).

F. Harary, *On the notion of balance of a signed graph*, Michigan Math. J. 2 (1953), 143–146,
<https://doi.org/10.1307/mmj/1028989917>.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

/-- **Parity of negative edges along an induced walk.** Let `σ : Sym2 V → Bool` be a signing and
`side : V → Bool`. For every walk `p` from `u` to `v` such that
`σ d.edge = (side d.fst ^^ side d.snd)` for every dart `d` of `p`, the number of edges of `p`
with `σ = true`, counted with multiplicity, is even if and only if `side u = side v`.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem even_countP_iff_of_forall_mem_darts (σ : Sym2 V → Bool) {side : V → Bool} :
    ∀ {u v : V} (p : G.Walk u v), (∀ d ∈ p.darts, σ d.edge = (side d.fst ^^ side d.snd)) →
      (Even (p.edges.countP σ) ↔ side u = side v)
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := w) h q, hd => by
    rw [darts_cons, List.forall_mem_cons] at hd
    have ih := even_countP_iff_of_forall_mem_darts σ q hd.2
    have h1 : σ s(u, w) = (side u ^^ side w) := hd.1
    rw [edges_cons, List.countP_cons, h1]
    revert ih
    cases side u <;> cases side w <;> cases side v <;> simp [Nat.even_add_one]

private theorem edges_eq_of_isPath_of_mem {u w : V} {t : G.Walk w u} (ht : t.IsPath)
    (huw : u ≠ w) (he : s(u, w) ∈ t.edges) : t.edges = [s(u, w)] := by
  cases t with
  | nil => simp at he
  | cons h' t' =>
    rw [cons_isPath_iff] at ht
    rw [edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl huw
      · obtain rfl := eq_nil_iff_nil.mpr (isPath_iff_nil.mp ht.1)
        simp [Sym2.eq_swap]
    · exact absurd (t'.snd_mem_support_of_mem_edges he) ht.2

/-- **Bypassing keeps the parity of negative edges.** Let `σ : Sym2 V → Bool` be a signing of `G`
such that every cycle of `G` has an even number of edges with `σ = true`. Then for every walk `p`
the path `p.bypass` has an even number of such edges if and only if `p` has.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem even_countP_bypass_iff [DecidableEq V] (σ : Sym2 V → Bool)
    (hc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even (c.edges.countP σ)) {u v : V}
    (p : G.Walk u v) : Even (p.bypass.edges.countP σ) ↔ Even (p.edges.countP σ) := by
  induction p with
  | nil => rfl
  | @cons u w v h q ih =>
    simp only [bypass]
    split_ifs with hs
    · have hr : q.bypass.IsPath := q.bypass_isPath
      have key : Even ((q.bypass.takeUntil u hs).edges.countP σ +
          if σ s(u, w) then 1 else 0) := by
        by_cases he : s(u, w) ∈ (q.bypass.takeUntil u hs).edges
        · rw [edges_eq_of_isPath_of_mem (hr.takeUntil hs) h.ne he]
          simp only [List.countP_cons, List.countP_nil]
          cases σ s(u, w) <;> decide
        · have := hc u _ ((cons_isCycle_iff _ h).2 ⟨hr.takeUntil hs, he⟩)
          simpa [edges_cons, List.countP_cons] using this
      have hsplit := congrArg (fun p => p.edges.countP σ) (q.bypass.take_spec hs)
      simp only [edges_append, List.countP_append] at hsplit
      rw [edges_cons, List.countP_cons, Nat.even_add, ← ih, ← hsplit, Nat.even_add]
      rw [Nat.even_add] at key
      tauto
    · simp only [edges_cons, List.countP_cons, Nat.even_add, ih]

/-- **Closed walks in a graph whose cycles are even.** Let `σ : Sym2 V → Bool` be a signing of `G`
such that every cycle of `G` has an even number of edges with `σ = true`. Then every closed walk
of `G` has an even number of such edges, counted with multiplicity.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem even_countP_of_forall_isCycle (σ : Sym2 V → Bool)
    (hc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even (c.edges.countP σ)) {u : V}
    (p : G.Walk u u) : Even (p.edges.countP σ) := by
  classical
  rw [← even_countP_bypass_iff σ hc p,
    eq_nil_iff_nil.mpr (isPath_iff_nil.mp (bypass_isPath p))]
  simp

private def pathSide [DecidableEq V] (σ : Sym2 V → Bool) : ∀ {u v : V}, G.Walk u v → V → Bool
  | _, _, .nil => fun _ => false
  | u, _, .cons (v := w) _ q => fun x => if x = u then false else (σ s(u, w) ^^ pathSide σ q x)

private theorem pathSide_start [DecidableEq V] (σ : Sym2 V → Bool) :
    ∀ {u v : V} (q : G.Walk u v), pathSide σ q u = false
  | _, _, .nil => rfl
  | _, _, .cons _ _ => by simp [pathSide]

private theorem pathSide_darts [DecidableEq V] (σ : Sym2 V → Bool) :
    ∀ {u v : V} (q : G.Walk u v), q.IsPath →
      ∀ d ∈ q.darts, σ d.edge = (pathSide σ q d.fst ^^ pathSide σ q d.snd)
  | _, _, .nil, _ => by simp
  | u, _, .cons (v := w) h q, hq => by
    rw [cons_isPath_iff] at hq
    have ih := pathSide_darts σ q hq.1
    intro d hd
    rw [darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · simp [pathSide, h.ne', pathSide_start]
    · have h1 : d.fst ≠ u := fun e =>
        hq.2 (by rw [← e]; exact q.dart_fst_mem_support_of_mem_darts hd)
      have h2 : d.snd ≠ u := fun e =>
        hq.2 (by rw [← e]; exact q.dart_snd_mem_support_of_mem_darts hd)
      simp only [pathSide, h1, h2, ↓reduceIte]
      rw [ih d hd]
      cases σ s(u, w) <;> cases pathSide σ q d.fst <;> cases pathSide σ q d.snd <;> rfl

/-- **Balanced cycles.** Let `σ : Sym2 V → Bool` be a signing and `c` a cycle of `G`. Some
assignment `side : V → Bool` satisfies `σ d.edge = (side d.fst ^^ side d.snd)` for every dart `d`
of `c` if and only if `c` has an even number of edges with `σ = true`.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem IsCycle.exists_side_iff_even (σ : Sym2 V → Bool) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    (∃ side : V → Bool, ∀ d ∈ c.darts, σ d.edge = (side d.fst ^^ side d.snd)) ↔
      Even (c.edges.countP σ) := by
  classical
  refine ⟨fun ⟨side, hs⟩ => (even_countP_iff_of_forall_mem_darts σ c hs).2 rfl, fun he => ?_⟩
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ w _ h q =>
    rw [cons_isCycle_iff] at hc
    refine ⟨pathSide σ q, ?_⟩
    rw [darts_cons, List.forall_mem_cons]
    refine ⟨?_, pathSide_darts σ q hc.1⟩
    rw [edges_cons, List.countP_cons] at he
    have hend := (even_countP_iff_of_forall_mem_darts σ q (pathSide_darts σ q hc.1)).trans
      (by rw [pathSide_start σ q, eq_comm])
    change σ s(u, w) = (pathSide σ q u ^^ pathSide σ q w)
    rw [pathSide_start σ q]
    revert he hend
    cases σ s(u, w) <;> cases pathSide σ q u <;> simp [Nat.even_add_one]

end Walk

/-- **Harary's balance theorem.** Let `σ : Sym2 V → Bool` be a signing of a simple graph `G`. Some
assignment `side : V → Bool` satisfies `σ s(u, v) = (side u ^^ side v)` for every edge `uv` of
`G` if and only if every cycle of `G` has an even number of edges with `σ = true`.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem exists_side_iff_forall_isCycle_even (σ : Sym2 V → Bool) :
    (∃ side : V → Bool, ∀ ⦃u v : V⦄, G.Adj u v → σ s(u, v) = (side u ^^ side v)) ↔
      ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even (c.edges.countP σ) := by
  refine ⟨fun ⟨side, hs⟩ v c _ => (Walk.even_countP_iff_of_forall_mem_darts σ c
    fun d _ => hs d.adj).2 rfl, fun hc => ?_⟩
  have hw : ∀ {a : V} (p : G.Walk a a), Even (p.edges.countP σ) := fun p =>
    Walk.even_countP_of_forall_isCycle σ hc p
  have hsame : ∀ {a v : V} (p q : G.Walk a v),
      (Even (p.edges.countP σ) ↔ Even (q.edges.countP σ)) := by
    intro a v p q
    have := hw (p.append q.reverse)
    rwa [Walk.edges_append, List.countP_append, Walk.edges_reverse, List.countP_reverse,
      Nat.even_add] at this
  have hroot : ∀ v, G.Reachable (Quot.out (G.connectedComponentMk v)) v := fun v =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  refine ⟨fun v => decide (Even ((hroot v).some.edges.countP σ)), fun u v huv => ?_⟩
  have hr : Quot.out (G.connectedComponentMk u) = Quot.out (G.connectedComponentMk v) :=
    congrArg Quot.out (ConnectedComponent.connectedComponentMk_eq_of_adj huv)
  change σ s(u, v) = (decide (Even ((hroot u).some.edges.countP σ)) ^^
    decide (Even ((hroot v).some.edges.countP σ)))
  have := hsame ((hroot u).some.append (Walk.cons huv Walk.nil))
    ((hroot v).some.copy hr.symm rfl)
  rw [Walk.edges_append, Walk.edges_copy, List.countP_append, Walk.edges_cons, Walk.edges_nil,
    List.countP_cons, List.countP_nil] at this
  revert this
  generalize (hroot u).some.edges.countP σ = A
  generalize (hroot v).some.edges.countP σ = B
  cases σ s(u, v) <;> by_cases ha : Even A <;> by_cases hb : Even B <;>
    simp [ha, hb, Nat.even_add_one]

open Classical in
/-- **Harary's balance theorem for edge labelings.** For an edge labeling `σ` of `G` by `Bool`,
some `side : V → Bool` satisfies `σ.IsInducedBy side` if and only if every cycle of `G` has an even
number of edges labeled `true`.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem EdgeLabeling.exists_isInducedBy_iff (σ : EdgeLabeling G Bool) :
    (∃ side : V → Bool, σ.IsInducedBy side) ↔
      ∀ (v : V) (c : G.Walk v v), c.IsCycle →
        Even (c.edges.countP fun e => if h : e ∈ G.edgeSet then σ ⟨e, h⟩ else false) := by
  rw [← exists_side_iff_forall_isCycle_even]
  refine exists_congr fun side => ⟨fun hs x y hxy => ?_, fun hs x y hxy => ?_⟩
  · have := hs hxy
    simp only [EdgeLabeling.get] at this
    simpa [hxy] using this
  · have := hs hxy
    simp only [EdgeLabeling.get]
    simpa [hxy] using this

/-- **Inducing assignments on a connected graph.** Let `G` be connected and `σ : Sym2 V → Bool`.
If `side₁` and `side₂` both satisfy `σ s(u, v) = (side u ^^ side v)` for every edge `uv` of
`G`, then `side₂ = side₁` or `side₂` is the complement of `side₁`.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem eq_or_eq_not_of_forall_adj (hG : G.Connected) {σ : Sym2 V → Bool}
    {side₁ side₂ : V → Bool}
    (h₁ : ∀ ⦃u v : V⦄, G.Adj u v → σ s(u, v) = (side₁ u ^^ side₁ v))
    (h₂ : ∀ ⦃u v : V⦄, G.Adj u v → σ s(u, v) = (side₂ u ^^ side₂ v)) :
    side₂ = side₁ ∨ side₂ = fun v => !side₁ v := by
  obtain ⟨a⟩ := hG.nonempty
  have key : ∀ v, (side₁ a = side₁ v ↔ side₂ a = side₂ v) := fun v => by
    obtain ⟨p⟩ := hG.preconnected a v
    rw [← Walk.even_countP_iff_of_forall_mem_darts σ p (fun d _ => h₁ d.adj),
      ← Walk.even_countP_iff_of_forall_mem_darts σ p (fun d _ => h₂ d.adj)]
  by_cases ha : side₂ a = side₁ a
  · left
    funext v
    have := key v
    revert this ha
    cases side₁ a <;> cases side₂ a <;> cases side₁ v <;> cases side₂ v <;> simp
  · right
    funext v
    have := key v
    revert this ha
    cases side₁ a <;> cases side₂ a <;> cases side₁ v <;> cases side₂ v <;> simp

/-- **Bipartite graphs are the graphs without odd cycles.** A simple graph `G` is bipartite if and
only if every cycle of `G` has even length. This is König's theorem, the classical criterion for
bipartite graphs; it is the case of Harary's balance theorem in which every edge is negative.

Source: F. Harary, On the notion of balance of a signed graph, Michigan Math. J. 2 (1953),
143–146, <https://doi.org/10.1307/mmj/1028989917>. -/
theorem isBipartite_iff_forall_isCycle_even :
    G.IsBipartite ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → Even c.length := by
  rw [isBipartite_iff_forall_walk_even_length]
  refine ⟨fun h v c _ => h v c, fun h v p => ?_⟩
  have := Walk.even_countP_of_forall_isCycle (fun _ => true) (fun v c hc => by
    simpa [List.countP_true, Walk.length_edges] using h v c hc) p
  simpa [List.countP_true, Walk.length_edges] using this

end SimpleGraph
