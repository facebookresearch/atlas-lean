/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPathDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Emit
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Passage
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Regular
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# SAT reduces to HAMILTONIAN PATH on line graphs of bipartite graphs

The reduction of SAT to HAMILTONIAN CIRCUIT on 3-connected cubic bipartite graphs, in
`HamiltonianCircuitThreeConnectedCubicBipartiteHardness`, sends every bit string to a cubic
bipartite graph. Let `0, …, n - 1` be the vertices of this graph. We extend it to a larger bipartite
graph (`root`): every vertex `v` gets a pendant edge `v, n + v`, the one at `0` is continued by an
edge `n, 2 * n`, and `0` gets a second pendant path `0, 2 * n + 1, 2 * n + 2`. The reduction returns
the line graph of `root`, which `ChromaticNumberLineGraphs.linePairs` writes down.

A Hamiltonian path of a line graph is an order of the edges of its root graph in which consecutive
edges share an end (`LineGraphHamiltonianPath.feasible_iff`).

* Such an order of `root` starts with one of the edges `n, 2 * n` and `2 * n + 1, 2 * n + 2` and
  ends with the other one. Two of the three edges of the cubic graph at a vertex are next to a
  pendant edge at this vertex. Hence consecutive pendant edges are at adjacent vertices
  (`Order.consecutive`), and the pendant edges follow a Hamiltonian circuit of the cubic graph
  (`hamiltonian_of_order`).
* Conversely, follow a Hamiltonian circuit. At each vertex list the pendant edge, then those of the
  remaining edges that are assigned to this vertex, then the edge to the next vertex
  (`order_of_hamiltonian`).

For the underlying NP-hardness result:

T.-H. Lai and S.-S. Wei, "The edge Hamiltonian path problem is NP-complete for bipartite
graphs", Information Processing Letters 46 (1993), 21-26, doi:10.1016/0020-0190(93)90191-B;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath

open Cslib.Complexity.Karp (edgeGraph)
open HamiltonianCircuitThreeConnectedCubicBipartite (Route)
open LineGraphHamiltonianPath (ShareEndpoint)

/-! ### The root graph -/

-- The list `es` is the edge list of a simple graph on `Fin n`.
private abbrev Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop := GraphColoring.WellFormed (n, es, 0)

-- The vertices `u` and `v` are adjacent in the graph with the edges `es`.
private abbrev Joined (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)

-- The vertex `x` is an end of the edge `e`.
private abbrev At (x : ℕ) (e : ℕ × ℕ) : Prop := e.1 = x ∨ e.2 = x

-- Among the edges of `root`, these are the `n + 1` added edges with an end below `n`.
private abbrev Pendant (n : ℕ) (e : ℕ × ℕ) : Prop := e.1 < n ∧ n ≤ e.2

-- The edges of the root graph for the graph with `n` vertices and the edges `es`. If
-- `n ≤ es.length`, as in a cubic graph, then every vertex gets a pendant edge. For other inputs
-- `List.take` keeps the list short enough to be computed in polynomial time.
private def root (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es ++ ((List.range es.length).take n).map (fun v => (v, n + v)) ++
    [(n, 2 * n), (0, 2 * n + 1), (2 * n + 1, 2 * n + 2)]

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem adj_iff {u v : Fin n} : (edgeGraph n es).Adj u v ↔ Joined es u v := by
  rw [edgeGraph, SimpleGraph.fromRel_adj, Joined, ne_eq, ne_eq, Fin.ext_iff]

private theorem root_eq (hl : n ≤ es.length) : root n es = es ++
    (List.range n).map (fun v => (v, n + v)) ++
      [(n, 2 * n), (0, 2 * n + 1), (2 * n + 1, 2 * n + 2)] := by
  rw [root, List.take_range, min_eq_left hl]

private theorem mem_root (hl : n ≤ es.length) {e : ℕ × ℕ} : e ∈ root n es ↔ e ∈ es ∨
    (e.1 < n ∧ e.2 = n + e.1) ∨ e = (n, 2 * n) ∨ e = (0, 2 * n + 1) ∨
      e = (2 * n + 1, 2 * n + 2) := by
  simp only [root_eq hl, List.append_assoc, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  grind

private theorem simple_root (hw : Simple n es) (hn : 0 < n) (hl : n ≤ es.length) :
    Simple (2 * n + 3) (root n es) := by
  refine ⟨?_, fun e he => ?_⟩
  · simp only [root_eq hl, List.nodup_append, hw.1, true_and]
    refine ⟨⟨List.nodup_range.map fun u v h => (Prod.ext_iff.1 h).1, fun e he f hf => ?_⟩, by simp,
      fun e he f hf => ?_⟩
    · have := hw.2 e he
      grind
    · have := hw.2 e
      grind
  · have := hw.2 e
    have := hw.2 (e.2, e.1)
    simp only [mem_root hl] at he ⊢
    grind

/-! ### A circuit from an order of the edges -/

-- The map `g` lists the `N` edges of the root graph, first the pendant path from `2 * n` to `0` and
-- last the one from `0` to `2 * n + 2`, so that consecutive edges share an end.
private structure Order (n : ℕ) (es : List (ℕ × ℕ)) (N : ℕ) (g : ℕ → ℕ × ℕ) : Prop where
  size : N = es.length + n + 3
  inj : ∀ i < N, ∀ j < N, g i = g j → i = j
  mem : ∀ i < N, g i ∈ root n es
  sur : ∀ e ∈ root n es, ∃ i < N, g i = e
  chain : ∀ i, i + 1 < N → ShareEndpoint (g i) (g (i + 1))
  first : g 0 = (n, 2 * n)
  second : g 1 = (0, n)
  penult : g (N - 2) = (0, 2 * n + 1)
  last : g (N - 1) = (2 * n + 1, 2 * n + 2)

namespace Order

variable {N : ℕ} {g : ℕ → ℕ × ℕ} (h : Order n es N g) (hw : Simple n es) (h3 : 3 ≤ n)
  (hl : n ≤ es.length) {i j x : ℕ}

include h hl

-- The pendant edge at a vertex other than `0`.
private theorem exists_pendant (hx : 0 < x) (hx' : x < n) :
    ∃ r, 1 < r ∧ r + 2 < N ∧ g r = (x, n + x) := by
  obtain ⟨r, hr, hr'⟩ := h.sur (x, n + x) ((mem_root hl).2 (.inr (.inl ⟨hx', rfl⟩)))
  have h₁ : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ N - 2 ∧ r ≠ N - 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
      simp only [h.first, h.second, h.penult, h.last, Prod.mk.injEq] at hr' <;> omega
  exact ⟨r, by omega, by omega, hr'⟩

include hw

-- The edges other than the first and the last one have an end below `n`.
private theorem kind (hi : 0 < i) (hi' : i + 1 < N) : (g i ∈ es ∧ (g i).1 < n ∧ (g i).2 < n) ∨
    ((g i).1 < n ∧ (g i).2 = n + (g i).1) ∨ g i = (0, 2 * n + 1) := by
  rcases (mem_root hl).1 (h.mem i (by omega)) with h' | h' | h' | h' | h'
  · exact .inl ⟨h', (hw.2 _ h').1, (hw.2 _ h').2.1⟩
  · exact .inr (.inl h')
  · exact absurd (h.inj i (by omega) 0 (by omega) (h'.trans h.first.symm)) (by omega)
  · exact .inr (.inr h')
  · exact absurd (h.inj i (by omega) (N - 1) (by omega) (h'.trans h.last.symm)) (by omega)

include h3

-- Apart from the first and the last edge, an edge next to a pendant edge at `x` is an edge of the
-- given graph at `x`.
private theorem beside (hi : 0 < i) (hi' : i + 1 < N) (hj : 0 < j) (hj' : j + 1 < N)
    (hij : i = j + 1 ∨ j = i + 1) (hm : Pendant n (g i)) : g j ∈ es ∧ At (g i).1 (g j) := by
  have h₀ := h.size
  have h₁ : ShareEndpoint (g i) (g j) := by
    rcases hij with rfl | rfl
    · have := h.chain j (by omega)
      grind
    · exact h.chain i (by omega)
  have h₂ : g i ≠ g j := fun h' => by
    have := h.inj i (by omega) j (by omega) h'
    omega
  have h₃ (k) (hk : k < N) (h' : g k = (0, n)) : k = 1 :=
    h.inj k hk 1 (by omega) (h'.trans h.second.symm)
  have h₄ (k) (hk : k < N) (h' : g k = (0, 2 * n + 1)) : k = N - 2 :=
    h.inj k hk (N - 2) (by omega) (h'.trans h.penult.symm)
  have := h₃ i (by omega)
  have := h₃ j (by omega)
  have := h₄ i (by omega)
  have := h₄ j (by omega)
  have := h.kind hw hl hi hi'
  have := h.kind hw hl hj hj'
  grind

variable (hd : ∀ x < n, ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e ∈ es ∧ At x e) → l.length ≤ 3)

include hd

-- Of two edges of the given graph at `x`, one is next to a pendant edge at `x`.
private theorem served (hx : x < n) (hij : i ≠ j) (hi : i < N) (hj : j < N)
    (mi : g i ∈ es ∧ At x (g i)) (mj : g j ∈ es ∧ At x (g j)) : ∃ r, (0 < r ∧ r + 1 < N) ∧
      (Pendant n (g r) ∧ (g r).1 = x) ∧ (i = r + 1 ∨ r = i + 1 ∨ j = r + 1 ∨ r = j + 1) := by
  have h₀ := h.size
  obtain ⟨r, s, r', s', hr, hs, hr', hs', hrs, hrs', hne, mr, mr'⟩ : ∃ r s r' s',
      (0 < r ∧ r + 1 < N) ∧ (0 < s ∧ s + 1 < N) ∧ (0 < r' ∧ r' + 1 < N) ∧ (0 < s' ∧ s' + 1 < N) ∧
      (r = s + 1 ∨ s = r + 1) ∧ (r' = s' + 1 ∨ s' = r' + 1) ∧ s ≠ s' ∧
      (Pendant n (g r) ∧ (g r).1 = x) ∧ (Pendant n (g r') ∧ (g r').1 = x) := by
    rcases x.eq_zero_or_pos with rfl | hx'
    · exact ⟨1, 2, N - 2, N - 3, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, h.second ▸ ⟨⟨hx, le_rfl⟩, rfl⟩, h.penult ▸ ⟨⟨hx, by dsimp only; omega⟩, rfl⟩⟩
    · obtain ⟨r, hr, hr', hg⟩ := h.exists_pendant hl hx' hx
      have h₁ : Pendant n (g r) ∧ (g r).1 = x := hg ▸ ⟨⟨hx, Nat.le_add_right n x⟩, rfl⟩
      exact ⟨r, r - 1, r, r + 1, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, h₁, h₁⟩
  have ms := h.beside hw h3 hl hr.1 hr.2 hs.1 hs.2 hrs mr.1
  have ms' := h.beside hw h3 hl hr'.1 hr'.2 hs'.1 hs'.2 hrs' mr'.1
  rw [mr.2] at ms
  rw [mr'.2] at ms'
  by_contra hn
  have h₁ : i ≠ s ∧ j ≠ s :=
    ⟨fun h' => hn ⟨r, hr, mr, by omega⟩, fun h' => hn ⟨r, hr, mr, by omega⟩⟩
  have h₂ : i ≠ s' ∧ j ≠ s' :=
    ⟨fun h' => hn ⟨r', hr', mr', by omega⟩, fun h' => hn ⟨r', hr', mr', by omega⟩⟩
  have h₃ : [i, j, s, s'].Nodup := by simp [hij, h₁, h₂, hne]
  have h₄ : ∀ k ∈ [i, j, s, s'], k < N ∧ g k ∈ es ∧ At x (g k) := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨hi, mi⟩, ⟨hj, mj⟩, ⟨by omega, ms⟩, ⟨by omega, ms'⟩, by simp⟩
  have := hd x hx ([i, j, s, s'].map g)
    (h₃.map_on fun a ha b hb => h.inj a (h₄ a ha).1 b (h₄ b hb).1)
    (List.forall_mem_map.2 fun k hk => (h₄ k hk).2)
  simp at this

-- The vertices of two consecutive pendant edges are adjacent.
private theorem consecutive {p q : ℕ} (hpq : p < q) (hp : 0 < p) (hq : q + 1 < N)
    (mp : Pendant n (g p)) (mq : Pendant n (g q)) (hno : ∀ k, p < k → k < q → ¬Pendant n (g k)) :
    Joined es (g p).1 (g q).1 := by
  have h₀ := h.size
  -- the edges between them are edges of the given graph
  have mk (k) (h₁ : p < k) (h₂ : k < q) : g k ∈ es ∧ (g k).1 < n ∧ (g k).2 < n := by
    have := h.kind hw hl (i := k) (by omega) (by omega)
    have := hno k h₁ h₂
    grind
  have hq₁ : p + 1 < q := by
    by_contra hq'
    have h₁ := h.beside hw h3 hl hp (by omega) (j := q) (by omega) hq (by omega) mp
    have := (hw.2 _ h₁.1).2.1
    omega
  have e₁ := (h.beside hw h3 hl hp (by omega) (j := p + 1) (by omega) (by omega) (by omega) mp).2
  have e₂ := (h.beside hw h3 hl (i := q) (by omega) hq (j := q - 1) (by omega) (by omega)
    (by omega) mq).2
  -- a common end of two of them is the vertex of a pendant edge next to one of them
  have key (k) (h₁ : p < k) (h₂ : k + 1 < q) : ∃ x, At x (g k) ∧ At x (g (k + 1)) ∧
      ((k = p + 1 ∧ (g p).1 = x) ∨ (k + 2 = q ∧ (g q).1 = x)) := by
    have hk := mk k h₁ (by omega)
    have hk' := mk (k + 1) (by omega) h₂
    obtain ⟨x, hx, h₃, h₄⟩ : ∃ x < n, At x (g k) ∧ At x (g (k + 1)) := by
      rcases h.chain k (by omega) with h' | h' | h' | h'
      · exact ⟨_, hk.2.1, .inl rfl, .inl h'.symm⟩
      · exact ⟨_, hk.2.1, .inl rfl, .inr h'.symm⟩
      · exact ⟨_, hk.2.2, .inr rfl, .inl h'.symm⟩
      · exact ⟨_, hk.2.2, .inr rfl, .inr h'.symm⟩
    obtain ⟨r, hr, mr, hrk⟩ := h.served hw h3 hl hd hx (i := k) (j := k + 1) (by omega) (by omega)
      (by omega) ⟨hk.1, h₃⟩ ⟨hk'.1, h₄⟩
    have : ¬(p < r ∧ r < q) := fun h' => hno r h'.1 h'.2 mr.1
    have : r = p ∨ r = q := by omega
    exact ⟨x, h₃, h₄, by grind⟩
  -- only the two pendant edges at `0` have the same vertex, and others lie between them
  have hne : (g p).1 ≠ (g q).1 := by
    intro h'
    have h₁ := h.kind hw hl hp (by omega)
    have h₂ := h.kind hw hl (i := q) (by omega) hq
    have h₃ : g p ≠ g q := fun h' => hpq.ne (h.inj p (by omega) q (by omega) h')
    have h₄ (h₅ : g p = (0, 2 * n + 1)) : False := by
      have := h.inj p (by omega) (N - 2) (by omega) (h₅.trans h.penult.symm)
      omega
    have h₅ : g q = (0, 2 * n + 1) := by grind
    have h₆ : g p = (0, n) := by grind
    have h₇ := h.inj p (by omega) 1 (by omega) (h₆.trans h.second.symm)
    have h₈ := h.inj q (by omega) (N - 2) (by omega) (h₅.trans h.penult.symm)
    obtain ⟨r, hr, hr', hg⟩ := h.exists_pendant hl one_pos (by omega)
    exact hno r (by omega) (by omega) (hg ▸ ⟨by dsimp only; omega, Nat.le_add_right n 1⟩)
  have done (k) (h₁ : p < k) (h₂ : k < q) (h₃ : At (g p).1 (g k)) (h₄ : At (g q).1 (g k)) :
      Joined es (g p).1 (g q).1 := by
    have := (mk k h₁ h₂).1
    refine ⟨hne, ?_⟩
    rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄
    · exact absurd (h₃.symm.trans h₄) hne
    · exact .inl (by rwa [← h₃, ← h₄])
    · exact .inr (by rwa [← h₃, ← h₄])
    · exact absurd (h₃.symm.trans h₄) hne
  rcases Nat.lt_or_ge (p + 2) q with hq₂ | hq₂
  · obtain ⟨x, h₁, h₂, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := key (p + 1) (by omega) (by omega)
    · rcases Nat.lt_or_ge (p + 3) q with hq₃ | hq₃
      · obtain ⟨y, h₃, -, ⟨h₄, -⟩ | ⟨-, rfl⟩⟩ := key (p + 2) (by omega) (by omega)
        · omega
        · exact done (p + 2) (by omega) (by omega) h₂ h₃
      · obtain rfl : q = p + 3 := by omega
        exact done (p + 2) (by omega) (by omega) h₂ e₂
    · exact done (p + 1) (by omega) (by omega) e₁ h₁
  · obtain rfl : q = p + 2 := by omega
    exact done (p + 1) (by omega) (by omega) e₁ e₂

end Order

-- If `S` relates the values of `f` at any two positions between which `f` drops every entry, then
-- the values that `f` keeps form a chain.
private theorem isChain_filterMap {α β : Type} {f : α → Option β} {S : β → β → Prop} {l : List α}
    (h : ∀ i j (hj : j < l.length) (hij : i < j), ∀ u ∈ f l[i], ∀ v ∈ f l[j],
      (∀ k (hk : k < j), i < k → f l[k] = none) → S u v) : (l.filterMap f).IsChain S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun i j hj hij u hu v hv hk => h (i + 1) (j + 1) (by simpa using hj)
      (by omega) u hu v hv fun k hk₁ hk₂ => by
        cases k with
        | zero => omega
        | succ k => exact hk k (by omega) (by omega)
    cases ha : f a with
    | none => simpa [ha] using ih
    | some u =>
      rw [List.filterMap_cons_some ha, List.isChain_cons]
      refine ⟨fun v hv => ?_, ih⟩
      rw [List.head?_filterMap, Option.mem_def, List.findSome?_eq_some_iff] at hv
      obtain ⟨l₁, b, l₂, rfl, hb, hl⟩ := hv
      refine h 0 (l₁.length + 1) (by simp) (by omega) u ha v (by simpa using hb) fun k hk hk' => ?_
      cases k with
      | zero => omega
      | succ k =>
        have : k < l₁.length := by omega
        simpa [this, List.getElem_append_left] using hl _ (List.getElem_mem this)

-- The vertex below `n` of a pendant edge.
private def label (n : ℕ) (e : ℕ × ℕ) : Option (Fin n) :=
  if h : Pendant n e then some ⟨e.1, h.1⟩ else none

private theorem label_eq_some {e : ℕ × ℕ} {v : Fin n} :
    label n e = some v ↔ e.1 = v ∧ n ≤ e.2 := by
  unfold label
  split <;> grind

private theorem label_eq_none {e : ℕ × ℕ} : label n e = none ↔ ¬Pendant n e := by
  simp [label]

-- If at most three edges of the given graph meet at every vertex, then an order of the edges of the
-- root graph in which consecutive edges share an end gives a Hamiltonian circuit.
private theorem hamiltonian_of_order (hw : Simple n es) (h3 : 3 ≤ n) (hl : n ≤ es.length)
    (hd : ∀ x < n, ∀ l : List (ℕ × ℕ), l.Nodup → (∀ e ∈ l, e ∈ es ∧ At x e) → l.length ≤ 3)
    {l : List (ℕ × ℕ)} (hp : l.Perm (root n es)) (hc : l.IsChain ShareEndpoint) :
    (edgeGraph n es).IsHamiltonian := by
  have hs := simple_root hw (by omega) hl
  have hN : l.length = es.length + n + 3 := by simp [hp.length_eq, root_eq hl, add_assoc]
  -- the order starts with one of the two outer edges and ends with the other one
  wlog ho : (∃ r, l = (n, 2 * n) :: (0, n) :: r) ∧
      ∃ r, l = r ++ [(0, 2 * n + 1), (2 * n + 1, 2 * n + 2)] generalizing l
  · have comm {e f : ℕ × ℕ} (h : ShareEndpoint e f) : ShareEndpoint f e := by grind
    -- an edge that shares an end with only one other edge is first or last, next to that edge
    have outer {a b : ℕ × ℕ} (ha : a ∈ root n es)
        (h : ∀ e ∈ root n es, e ≠ a → ShareEndpoint a e → e = b) :
        (∃ r, l = a :: b :: r) ∨ ∃ r, l = r ++ [b, a] := by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem (hp.mem_iff.2 ha)
      have hn := hp.nodup_iff.2 hs.1
      rcases p.eq_nil_or_concat' with rfl | ⟨p, x, rfl⟩ <;> rcases q with _ | ⟨y, q⟩
      · simp at hN
      · obtain rfl := h y (hp.mem_iff.1 (by simp)) (by grind) (by simp_all)
        exact .inl ⟨q, rfl⟩
      · obtain rfl := h x (hp.mem_iff.1 (by simp)) (by grind) (comm (by simp_all))
        exact .inr ⟨p, by simp⟩
      · obtain rfl := h y (hp.mem_iff.1 (by simp)) (by grind) (by simp_all)
        obtain rfl := h x (hp.mem_iff.1 (by simp)) (by grind) (comm (by simp_all))
        simp [List.nodup_append] at hn
    have h₁ := outer (a := (n, 2 * n)) (b := (0, n)) ((mem_root hl).2 (by simp)) fun e he => by
      have := hw.2 e
      rw [mem_root hl] at he
      grind
    have h₂ := outer (a := (2 * n + 1, 2 * n + 2)) (b := (0, 2 * n + 1))
      ((mem_root hl).2 (by simp)) fun e he => by
        have := hw.2 e
        rw [mem_root hl] at he
        grind
    refine this (l := l.reverse) (l.reverse_perm.trans hp)
      (List.isChain_reverse.2 (hc.imp fun _ _ => comm)) (by simpa) ?_
    rcases h₁ with h₁ | ⟨r, hr⟩ <;> rcases h₂ with ⟨r', hr'⟩ | h₂
    · obtain ⟨r, rfl⟩ := h₁
      simp only [List.cons.injEq, Prod.mk.injEq] at hr'
      omega
    · exact absurd ⟨h₁, h₂⟩ ho
    · exact ⟨⟨r.reverse, by simp [hr]⟩, r'.reverse, by simp [hr']⟩
    · obtain ⟨r', rfl⟩ := h₂
      have := congrArg List.getLast? hr
      simp at this
  obtain ⟨⟨r, hr⟩, r', hr'⟩ := ho
  have hg {i : ℕ} (hi : i < l.length) : l.getD i (0, 0) = l[i] := List.getD_eq_getElem _ _ hi
  have hlen : r'.length + 2 = l.length := by simp [hr']
  have o : Order n es l.length fun i => l.getD i (0, 0) := by
    refine ⟨hN, fun i hi j hj h => ?_, fun i hi => ?_, fun e he => ?_, fun i hi => ?_,
      by simp [hr], by simp [hr], ?_, ?_⟩
    · rw [hg hi, hg hj] at h
      exact (hp.nodup_iff.2 hs.1).getElem_inj_iff.1 h
    · rw [hg hi]
      exact hp.mem_iff.1 (List.getElem_mem hi)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.mem_iff.2 he)
      exact ⟨i, hi, hg hi⟩
    · rw [hg hi, hg (by omega)]
      exact List.isChain_iff_getElem.1 hc i hi
    · rw [← hlen, hr']
      simp
    · rw [← hlen, hr']
      simp
  -- the vertices of the pendant edges
  let z : Fin n := ⟨0, by omega⟩
  have hz₁ : label n (0, n) = some z := label_eq_some.2 ⟨rfl, le_rfl⟩
  have hz₂ : label n (0, 2 * n + 1) = some z := label_eq_some.2 ⟨rfl, by dsimp only; omega⟩
  have hn₁ : label n (n, 2 * n) = none := label_eq_none.2 (by simp)
  have hn₂ : label n (2 * n + 1, 2 * n + 2) = none := label_eq_none.2 (by simp; omega)
  obtain ⟨c, hc₁⟩ : ∃ c, l.filterMap (label n) = z :: c := ⟨r.filterMap (label n), by
    rw [hr, List.filterMap_cons_none hn₁, List.filterMap_cons_some hz₁]⟩
  obtain ⟨c', hc₂⟩ : ∃ c, l.filterMap (label n) = c ++ [z] := ⟨r'.filterMap (label n), by
    rw [hr', List.filterMap_append, List.filterMap_cons_some hz₂, List.filterMap_cons_none hn₂,
      List.filterMap_nil]⟩
  have hc₃ : (z :: c).Perm (List.finRange n ++ [z]) := by
    rw [← hc₁]
    refine (hp.filterMap _).trans (.of_eq ?_)
    rw [root_eq hl, List.filterMap_append, List.filterMap_append,
      List.filterMap_eq_nil_iff.2 fun e he => label_eq_none.2 fun h => by
        have := (hw.2 e he).2.1
        omega, List.nil_append, List.filterMap_cons_none hn₁, List.filterMap_cons_some hz₂,
      List.filterMap_cons_none hn₂, List.filterMap_nil, ← List.map_coe_finRange_eq_range,
      List.map_map, List.filterMap_map]
    exact congrArg (· ++ [z]) ((List.filterMap_congr fun v _ =>
      label_eq_some.2 ⟨rfl, Nat.le_add_right _ _⟩).trans List.filterMap_some)
  have hc₄ := (List.perm_cons z).1 (hc₃.trans List.perm_append_comm)
  refine .of_cyclic_list _ (z :: c) (by simp) ?_
    (hc₁ ▸ isChain_filterMap fun i j hj hij u hu v hv hk => ?_)
    (hc₄.nodup_iff.2 (List.nodup_finRange n)) (fun v => hc₄.mem_iff.2 (List.mem_finRange v))
    (by simpa [hc₄.length_eq] using h3)
  · simp only [← hc₁, hc₂, List.getLast_append_singleton]
    simp only [← hc₂, hc₁, List.head_cons]
  · rw [Option.mem_def, label_eq_some, ← hg (by omega)] at hu hv
    rw [adj_iff, ← hu.1, ← hv.1]
    have h₁ : i ≠ 0 := by
      rintro rfl
      have := congrArg Prod.fst o.first
      dsimp only at this
      omega
    have h₂ : j ≠ l.length - 1 := by
      rintro rfl
      have := congrArg Prod.fst o.last
      dsimp only at this
      omega
    refine o.consecutive hw h3 hl hd hij (by omega) (by omega) (by omega) (by omega)
      fun k h₃ h₄ => ?_
    rw [hg (by omega)]
    exact label_eq_none.1 (hk k h₄ h₃)

/-! ### An order of the edges from a circuit -/

-- A Hamiltonian circuit as a list of directed edges.
private theorem exists_route (h3 : 3 ≤ n) (hG : (edgeGraph n es).IsHamiltonian) :
    ∃ e, Route (· < n) (Joined es) e := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle ⟨0, by omega⟩
  have ht := hp.isHamiltonian_tail
  refine ⟨_, Route.of_list (l := p.tail.support.map Fin.val) (a := p.snd) ⟨?_, fun x => ?_⟩ ?_ ?_⟩
  · exact ht.isPath.support_nodup.map Fin.val_injective
  · simp only [List.mem_map]
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, ht.mem_support _, rfl⟩⟩
  · rw [List.head?_map, List.head?_eq_some_head p.tail.support_ne_nil, p.tail.head_support]
    rfl
  · rw [← List.map_singleton (f := Fin.val), ← List.map_append, List.isChain_map]
    refine (p.tail.isChain_adj_support.append (List.isChain_singleton _) ?_).imp
      fun u v => adj_iff.1
    simp [List.getLast?_eq_some_getLast p.tail.support_ne_nil, p.adj_snd hp.isCycle.not_nil]

-- A Hamiltonian circuit gives such an order.
private theorem order_of_hamiltonian (hw : Simple n es) (h3 : 3 ≤ n) (hl : n ≤ es.length)
    (hG : (edgeGraph n es).IsHamiltonian) :
    ∃ l : List (ℕ × ℕ), l.Perm (root n es) ∧ l.IsChain ShareEndpoint := by
  obtain ⟨e, h⟩ := exists_route h3 hG
  obtain ⟨_, next, hf⟩ := h.functions
  have hnext (x : ℕ) (hx : x < n) : (x, next x) ∈ e := (hf x hx).2
  have hn (x : ℕ) (hx : x < n) : next x < n ∧ Joined es x (next x) ∧ next (next x) ≠ x := by
    refine ⟨h.right (hnext x hx), h.step (hnext x hx), fun h' => ?_⟩
    have h₁ := hnext _ (h.right (hnext x hx))
    rw [h'] at h₁
    have h₂ (z : ℕ) (hz : z < n) := h.two (hnext x hx) h₁ hz
    have := h₂ 0 (by omega)
    have := h₂ 1 (by omega)
    have := h₂ 2 (by omega)
    omega
  -- the edge from `x` to the next vertex, the vertex at which an edge is listed, and the edges that
  -- are listed at `x`
  let last (x : ℕ) : ℕ × ℕ := if (x, next x) ∈ es then (x, next x) else (next x, x)
  let f (e : ℕ × ℕ) : ℕ := if e.2 < n ∧ next e.2 = e.1 then e.2 else e.1
  let block (x : ℕ) : List (ℕ × ℕ) :=
    (x, n + x) :: es.filter (fun e => decide (f e = x ∧ e ≠ last x)) ++ [last x]
  have hlast (x : ℕ) (hx : x < n) : last x ∈ es ∧ f (last x) = x := by
    have := hn x hx
    have := hw.2 (last x)
    grind
  have hat (x : ℕ) (hx : x < n) (e : ℕ × ℕ) (he : e ∈ block x) : At x e := by
    have := hw.2 e
    grind
  obtain ⟨g, hg⟩ : ∃ g, Route (fun e => e ∈ es ∨ (e.1 < n ∧ e.2 = n + e.1)) ShareEndpoint g := by
    refine h.expand (a := 0) (by omega : 0 < n) f (fun e he => ?_) (fun x => (x, n + x)) last
      (fun x hx => ⟨block x, ⟨?_, fun e => ?_⟩, ?_, rfl, List.getLast?_concat⟩) fun x y hxy => ?_
    · have h₁ : e.1 < n := he.elim (fun he => (hw.2 e he).1) (·.1)
      dsimp only [f]
      split_ifs with h₂
      exacts [h₂.1, h₁]
    · have h₁ : (x, n + x) ∉ es := fun h' => by
        have := (hw.2 _ h').2.1
        omega
      have h₂ : (x, n + x) ≠ last x := fun h' => h₁ (h' ▸ (hlast x hx).1)
      simp [block, List.nodup_append, hw.1.filter, h₁, h₂]
    · have h₁ (h₂ : e.2 = n + e.1) : f e = e.1 := by simp [f, h₂]
      have h₂ : e = (x, n + x) ↔ e.2 = n + e.1 ∧ e.1 = x := by
        rw [Prod.ext_iff]
        dsimp only
        omega
      have h₃ := hlast x hx
      simp only [block, List.cons_append, List.mem_cons, List.mem_append, List.mem_filter,
        decide_eq_true_eq, List.not_mem_nil, or_false, h₂]
      constructor
      · rintro (h₄ | ⟨h₄, h₅, -⟩ | rfl)
        · exact ⟨.inr ⟨h₄.2 ▸ hx, h₄.1⟩, (h₁ h₄.1).trans h₄.2⟩
        · exact ⟨.inl h₄, h₅⟩
        · exact ⟨.inl h₃.1, h₃.2⟩
      · rintro ⟨h₄ | h₄, h₅⟩
        · exact .inr ((em (e = last x)).elim .inr fun h₆ => .inl ⟨h₄, h₅, h₆⟩)
        · exact .inl ⟨h₄.2, (h₁ h₄.2).symm.trans h₅⟩
    · refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
      have h₁ := hat x hx a ha
      have h₂ := hat x hx b hb
      clear * - h₁ h₂
      grind
    · obtain rfl := h.out_eq hxy (hnext x (h.left hxy))
      dsimp only [last]
      split <;> simp [ShareEndpoint]
  obtain ⟨l, hl', hhd, hc⟩ := hg.listing (a := (0, n)) (.inr ⟨by dsimp only; omega, rfl⟩)
  have hs := simple_root hw (by omega) hl
  rw [root_eq hl] at hs
  refine ⟨(n, 2 * n) :: (l ++ [(0, 2 * n + 1), (2 * n + 1, 2 * n + 2)]), ?_, ?_⟩
  · rw [root_eq hl]
    refine List.perm_middle.symm.trans (.append_right _ ?_)
    refine (List.perm_ext_iff_of_nodup hl'.1 (List.nodup_append.1 hs.1).1).2 fun e => ?_
    rw [hl'.2 e]
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact or_congr_right ⟨fun h => ⟨e.1, h.1, Prod.ext rfl h.2.symm⟩,
      fun ⟨v, hv, h⟩ => h ▸ ⟨hv, rfl⟩⟩
  · obtain ⟨h₁, -, h₂⟩ := List.isChain_append.1 (hc.imp fun _ _ h => hg.step h)
    refine List.isChain_cons.2 ⟨?_, h₁.append (by simp [ShareEndpoint]) fun e he e' he' => ?_⟩
    · simp [hhd, ShareEndpoint]
    · obtain rfl : (0, 2 * n + 1) = e' := by simpa using he'
      have h₃ := h₂ e he (0, n) rfl
      have h₄ := ((hl'.2 e).1 (List.mem_of_getLast? he)).imp_left (hw.2 e)
      simp only [ShareEndpoint] at h₃ ⊢
      omega

/-! ### The reduction -/

open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)
open ChromaticNumberLineGraphs (linePairs linePairs_adj linePairs_wellFormed exists_linePairs_iso
  polyRaw_linePairs)
open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode bitDecode_bitEncode)
open Cslib.Complexity.PolynomialEncoding

-- The line graph of the root graph of a graph with `i.1` vertices and the edges `i.2`.
private def toInstance (i : ℕ × List (ℕ × ℕ)) : HamiltonianPathUndirectedInstance :=
  ((root i.1 i.2).length, linePairs (root i.1 i.2))

private theorem polyToInstance : PolyRaw toInstance := by
  have h : PolyRaw fun i : ℕ × List (ℕ × ℕ) => root i.1 i.2 := by
    unfold root
    fun_prop
  exact (h.comp .length).pair (h.comp polyRaw_linePairs)

private theorem feasible_iff : HamiltonianPathUndirectedFeasible (toInstance (n, es)) ↔
    ∃ l : List (ℕ × ℕ), l.Perm (root n es) ∧ l.IsChain ShareEndpoint := by
  have h : HamiltonianPathUndirected.Graph (toInstance (n, es)) = HamiltonianPathUndirected.Graph
      (LineGraphHamiltonianPath.toLineGraphInstance (0, root n es)) := by
    ext a b
    exact (linePairs_adj _ a b).trans
      (LineGraphHamiltonianPath.line_adj_iff (0, root n es) a b).symm
  rw [← LineGraphHamiltonianPath.feasible_iff (0, root n es), HamiltonianPathUndirectedFeasible, h]
  rfl

private theorem isBipartite_iff (hw : Simple n es) :
    (edgeGraph n es).IsBipartite ↔ ∃ c : ℕ → Bool, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v < n then decide (c ⟨v, h⟩ = 0) else false, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    have := c.valid (adj_iff.2 ⟨h₃, .inl he⟩ : (edgeGraph n es).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩)
    simp only [h₁, h₂, ↓reduceDIte, ne_eq, decide_eq_decide]
    omega
  · rintro ⟨c, hc⟩
    refine (SimpleGraph.Coloring.mk (fun v : Fin n => c v) fun {u v} h => ?_).colorable
    exact (adj_iff.1 h).2.elim (hc _) fun h => (hc _ h).symm

private theorem isBipartiteLineGraph (hw : Simple n es) (hn : 0 < n) (hl : n ≤ es.length)
    (hb : (edgeGraph n es).IsBipartite) :
    IsBipartiteLineGraph (HamiltonianPathUndirected.Graph (toInstance (n, es))) := by
  have hr := simple_root hw hn hl
  obtain ⟨φ, -⟩ := exists_linePairs_iso hr
  obtain ⟨c, hc⟩ := (isBipartite_iff hw).1 hb
  refine ⟨_, _, (isBipartite_iff hr).2 ⟨fun v => if v < n then c v else if v < 2 * n then !c (v - n)
    else if v = 2 * n + 1 then !c 0 else c 0, fun e he => ?_⟩, ⟨φ⟩⟩
  have h₁ : ¬2 * n + 1 < n := by omega
  have h₂ : ¬2 * n + 1 < 2 * n := by omega
  have h₃ : ¬2 * n + 2 < n := by omega
  have h₄ : ¬2 * n + 2 < 2 * n := by omega
  rcases (mem_root hl).1 he with h | ⟨h₅, h₆⟩ | rfl | rfl | rfl
  · simpa [(hw.2 e h).1, (hw.2 e h).2.1] using hc e h
  · simp [h₅, h₆, show n + e.1 < 2 * n by omega]
  all_goals simp [hn, h₁, h₂, h₃, h₄]

open Classical in
private theorem length_le_three (hw : Simple n es) (hr : (edgeGraph n es).IsRegularOfDegree 3)
    (x : ℕ) (hx : x < n) (l : List (ℕ × ℕ)) (hl : l.Nodup) (h : ∀ e ∈ l, e ∈ es ∧ At x e) :
    l.length ≤ 3 := by
  let f (e : ℕ × ℕ) : ℕ := if e.1 = x then e.2 else e.1
  rw [← hr ⟨x, hx⟩, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.toFinset_card_of_nodup hl]
  refine Finset.card_le_card_of_injOn f (fun e he => ?_) fun e he e' he' hee => ?_
  · obtain ⟨h₁, h₂⟩ := h e (List.mem_toFinset.1 he)
    obtain ⟨h₃, h₄, h₅, -⟩ := hw.2 e h₁
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, SimpleGraph.mem_neighborFinset,
      adj_iff, Fin.valEmbedding_apply]
    by_cases h₆ : e.1 = x
    · subst h₆
      exact ⟨⟨e.2, h₄⟩, ⟨h₅, .inl h₁⟩, by simp [f]⟩
    · obtain rfl := h₂.resolve_left h₆
      exact ⟨⟨e.1, h₃⟩, ⟨h₅.symm, .inr h₁⟩, by simp [f, h₆]⟩
  · obtain ⟨h₁, h₂⟩ := h e (List.mem_toFinset.1 he)
    obtain ⟨h₃, h₄⟩ := h e' (List.mem_toFinset.1 he')
    have := hw.2 e h₁
    grind

open Classical in
private theorem le_length (hw : Simple n es) (hr : (edgeGraph n es).IsRegularOfDegree 3) :
    n ≤ es.length := by
  obtain ⟨φ, -⟩ := exists_linePairs_iso hw
  have h := (edgeGraph n es).sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr φ.toEquiv, Fintype.card_fin] at h
  simp only [hr.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

-- A cubic bipartite graph is sent to a yes-instance exactly when it is Hamiltonian.
open Classical in
private theorem dec_iff (hw : Simple n es) (h3 : 3 ≤ n)
    (hr : (edgeGraph n es).IsRegularOfDegree 3) (hb : (edgeGraph n es).IsBipartite) :
    bipartiteLineGraphHamiltonianPathDec (bitEncode (toInstance (n, es))) = true ↔
      (edgeGraph n es).IsHamiltonian := by
  have hl := le_length hw hr
  have h : WellFormed (toInstance (n, es)) :=
    ⟨⟨by simp [toInstance, root], linePairs_wellFormed _ 0⟩,
      isBipartiteLineGraph hw (by omega) hl hb⟩
  simp only [bipartiteLineGraphHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq, h,
    true_and, feasible_iff]
  exact ⟨fun ⟨_, hp, hc⟩ => hamiltonian_of_order hw h3 hl (length_le_three hw hr) hp hc,
    order_of_hamiltonian hw h3 hl⟩

open Cslib.Complexity.Karp in
open HamiltonianCircuitThreeConnectedCubicBipartite in
/-- **SAT reduces to HAMILTONIAN PATH on line graphs of bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lai and Wei (1993); Garey and Johnson (1979), [GT39]. -/
public theorem satDec_polyManyOneRed_bipartiteLineGraphHamiltonianPath :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bipartiteLineGraphHamiltonianPathDec := by
  obtain ⟨f, hf, he⟩ := Emit.transducer
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  refine ⟨fun x => bitEncode ((bitDecode (f (reduceHam x))).elim (0, []) toInstance),
    ((isPolyTime_reduceHam.comp hf).comp (PolyRaw.decodeElim hc hd polyToInstance (0, []))).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht, -⟩ := HamiltonianPathUndirected.Internal.ham_range x
  have hk : 0 < n + 1 := by omega
  have h3 : 3 ≤ (render (n + 1) (closed s t n es)).1 := (Layout.large hk).le
  dsimp only
  rw [satDec_eq_hamPathDec_reduceHam, hx, he, bitDecode_bitEncode, Option.elim_some,
    Bool.eq_iff_iff, hamPathDec_encodeP, close_iff hs ht, Layout.tours (by omega)]
  exact (and_iff_right h3).trans
    (dec_iff (Layout.simple hk _).2 h3 (Layout.regular hk _) (Layout.bipartite hk _)).symm

end MetaMathlibExt.Complexity.NPComplete.BipartiteLineGraphHamiltonianPath
