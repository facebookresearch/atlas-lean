/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.Enum
import Mathlib.Tactic.IntervalCases
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to Steiner tree on chordal bipartite graphs

The reduction passes through monotone 3-SAT. A complete bipartite core contains two truth
choices per literal occurrence. Pairs of terminals enforce clause satisfaction and agreement
between occurrences of the same variable. The vertex budget permits one choice per occurrence.
The edge list and budget are emitted by composition of polynomial-time operations.

## Main result

* `satDec_polyManyOneRed_steinerTreeChordalBipartite`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

/-- `G` is chordal bipartite: bipartite, and every cycle of length at least `6` has a chord
(Mathlib's `Walk.IsChord`: an edge of `G` between two vertices of the cycle that is not an edge of
the cycle). -/
def IsChordalBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ ∀ (v : V) (c : G.Walk v v), c.IsCycle → 6 ≤ c.length → ∃ e, c.IsChord e

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, its graph is chordal bipartite, it has at least one vertex, and `K` is
positive. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    IsChordalBipartite (SteinerTree.Graph i i.2.1) ∧ 0 < i.1 ∧ 0 < i.2.2.2

/-- The parent instance with edge budget `K - 1` (a tree with at most `K` vertices has at most
`K - 1` edges). -/
def toEdgeBudget (i : SteinerTreeInstance) : SteinerTreeInstance :=
  (i.1, i.2.1, i.2.2.1, i.2.2.2 - 1)

open Classical in
/-- STEINER TREE IN CHORDAL BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def steinerTreeChordalBipartiteDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible (toEdgeBudget i))
  | none => false

open SimpleGraph MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL

private abbrev Condition := List ℕ × List ℕ
private abbrev Edge := ℕ × ℕ × ℕ
private abbrev V (n : ℕ) (cs : List Condition) := Fin (2 * (n + cs.length))

private def choices (cs : List Condition) (j b : ℕ) : List ℕ :=
  let c := cs[j]?.getD ([], [])
  if b = 0 then c.1 else c.2

private def linked (n : ℕ) (cs : List Condition) (x y : ℕ) : Bool :=
  if x < n then
    if y < n then true else (choices cs (y - n) 0).contains x
  else
    if y < n then (choices cs (x - n) 1).contains y else x == y

private def edge (p : ℕ × ℕ) : Edge := (2 * p.1, 2 * p.2 + 1, 1)

private def edges (n : ℕ) (cs : List Condition) : List Edge :=
  let vs := List.range (n + cs.length)
  ((vs.product vs).filter fun p => linked n cs p.1 p.2).map edge

private def terminals (n : ℕ) (cs : List Condition) : List ℕ :=
  0 :: 1 :: (List.range (2 * cs.length)).map (2 * n + ·)

private abbrev build (n : ℕ) (cs : List Condition) : SteinerTreeInstance :=
  (2 * (n + cs.length), edges n cs, terminals n cs, n + 1 + 2 * cs.length)

private abbrev graph (n : ℕ) (cs : List Condition) :=
  SteinerTree.Graph (build n cs) (edges n cs)

private def part {m : ℕ} (v : Fin m) : ℕ := v.val % 2

private def index {m : ℕ} (v : Fin m) : ℕ := v.val / 2

private def vertex (n : ℕ) (cs : List Condition) (i b : ℕ)
    (hi : i < n + cs.length) (hb : b < 2) : V n cs :=
  ⟨2 * i + b, by omega⟩

@[simp] private theorem index_vertex {n cs i b} {hi : i < n + List.length cs} {hb : b < 2} :
    index (vertex n cs i b hi hb) = i := by
  change (2 * i + b) / 2 = i
  omega

@[simp] private theorem part_vertex {n cs i b} {hi : i < n + List.length cs} {hb : b < 2} :
    part (vertex n cs i b hi hb) = b := by
  change (2 * i + b) % 2 = b
  omega

private theorem index_lt {n cs} (v : V n cs) : index v < n + cs.length := by
  have := v.isLt
  unfold index
  omega

private theorem part_lt {m : ℕ} (v : Fin m) : part v < 2 := Nat.mod_lt _ (by decide)

private theorem vertex_eq {m : ℕ} {u v : Fin m} (h : index u = index v)
    (hb : part u = part v) : u = v := by
  apply Fin.ext
  unfold index at h
  unfold part at hb
  omega

private theorem edge_injective : Function.Injective edge := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [edge, Prod.mk.injEq] at h ⊢
  omega

private theorem mem_edges {n cs x y} :
    edge (x, y) ∈ edges n cs ↔
      x < n + cs.length ∧ y < n + cs.length ∧ linked n cs x y = true := by
  simp [edges, edge_injective.eq_iff, and_assoc]

private theorem mem_terminals {n : ℕ} {cs : List Condition} {v : V n cs} :
    v.val ∈ terminals n cs ↔ index v = 0 ∨ n ≤ index v := by
  have hv := v.isLt
  simp only [terminals, List.mem_cons, List.mem_map, List.mem_range, index]
  constructor
  · rintro (h | h | ⟨i, hi, h⟩) <;> omega
  · rintro (h | h)
    · omega
    · exact Or.inr (Or.inr ⟨v.val - 2 * n, by omega, by omega⟩)

private theorem adj_list {i : SteinerTreeInstance} {es : List Edge} {u v : Fin i.1} :
    (SteinerTree.Graph i es).Adj u v ↔ u ≠ v ∧
      ∃ e ∈ es, (e.1 = u.val ∧ e.2.1 = v.val) ∨ (e.1 = v.val ∧ e.2.1 = u.val) := by
  simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_map, Prod.mk.injEq]
  aesop

private theorem oriented_adj {n cs} {u v : V n cs} (hu : part u = 0) (hv : part v = 1) :
    (graph n cs).Adj u v ↔ linked n cs (index u) (index v) = true := by
  have he : u.val = 2 * index u := by unfold part at hu; unfold index; omega
  have ho : v.val = 2 * index v + 1 := by unfold part at hv; unfold index; omega
  have hne : u ≠ v := fun h => by simp [h, hv] at hu
  rw [adj_list]
  constructor
  · rintro ⟨_, e, hem, hab⟩
    obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp hem
    rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [edge] at h₁ h₂
    · have hx : x = index u := by omega
      have hy : y = index v := by omega
      simpa only [hx, hy] using (mem_edges.mp hem).2.2
    · omega
  · intro h
    refine ⟨hne, _, mem_edges.mpr ⟨index_lt u, index_lt v, h⟩, Or.inl ⟨?_, ?_⟩⟩
    · exact he.symm
    · exact ho.symm

private theorem adj_parts {n cs} {u v : V n cs} (h : (graph n cs).Adj u v) :
    part u ≠ part v := by
  obtain ⟨_, e, hem, hab⟩ := adj_list.mp h
  obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp hem
  unfold part
  rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [edge] at h₁ h₂ <;> omega

private theorem core_adj {n cs} {u v : V n cs}
    (hu : index u < n) (hv : index v < n) (hb : part u ≠ part v) :
    (graph n cs).Adj u v := by
  have := part_lt u
  have := part_lt v
  by_cases h : part u = 0
  · exact (oriented_adj h (by omega)).mpr (by simp [linked, hu, hv])
  · exact ((oriented_adj (u := v) (v := u) (by omega) (by omega)).mpr
      (by simp [linked, hu, hv])).symm

private theorem term_adj {n cs} {u v : V n cs}
    (hu : n ≤ index u) (hv : n ≤ index v) :
    (graph n cs).Adj u v ↔ part u ≠ part v ∧ index u = index v := by
  have hu' := part_lt u
  have hv' := part_lt v
  have aux {a b : V n cs} (ha : n ≤ index a) (hb : n ≤ index b)
      (h₀ : part a = 0) (h₁ : part b = 1) :
      (graph n cs).Adj a b ↔ index a = index b := by
    rw [oriented_adj h₀ h₁]
    simp [linked, ha.not_gt, hb.not_gt]
  constructor
  · intro h
    have hp := adj_parts h
    exact ⟨hp, if h₀ : part u = 0 then (aux hu hv h₀ (by omega)).mp h
      else ((aux hv hu (by omega) (by omega)).mp h.symm).symm⟩
  · rintro ⟨hp, he⟩
    by_cases h₀ : part u = 0
    · exact (aux hu hv h₀ (by omega)).mpr he
    · exact ((aux hv hu (by omega) (by omega)).mpr he.symm).symm

private theorem cross_adj {n cs} {u v : V n cs} (hu : index u < n) (hv : n ≤ index v) :
    (graph n cs).Adj u v ↔ part u ≠ part v ∧ index u ∈ choices cs (index v - n) (part u) := by
  have hu' := part_lt u
  have hv' := part_lt v
  have aux (h : part u ≠ part v) :
      (graph n cs).Adj u v ↔ index u ∈ choices cs (index v - n) (part u) := by
    by_cases h₀ : part u = 0
    · rw [oriented_adj h₀ (by omega), h₀]
      simp [linked, hu, hv.not_gt]
    · have h₁ : part u = 1 := by omega
      rw [SimpleGraph.adj_comm, oriented_adj (by omega) h₁, h₁]
      simp [linked, hu, hv.not_gt]
  exact ⟨fun h => ⟨adj_parts h, (aux (adj_parts h)).mp h⟩, fun h => (aux h.1).mpr h.2⟩

-- An index in a list with several choices occurs in at most one such list on its side.
private def Separated (cs : List Condition) : Prop :=
  ∀ j k b x y z : ℕ, x ≠ y → x ≠ z →
    x ∈ choices cs j b → y ∈ choices cs j b →
    x ∈ choices cs k b → z ∈ choices cs k b → j = k

private theorem adjacent_positions {W : Type} {G : SimpleGraph W} {v : W}
    {c : G.Walk v v} (hc : c.IsCycle) (hn : c.IsChordless)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (ha : G.Adj (c.getVert i) (c.getVert j)) :
    i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = c.length) ∨
      (j = 0 ∧ i + 1 = c.length) := by
  obtain ⟨k, hk, he⟩ := (c.mk_mem_edges_iff_exists).mp
    (hn.mem_edges (c.getVert_mem_support _) (c.getVert_mem_support _) ha)
  have inj {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
      (he : c.getVert a = c.getVert b) : a = b :=
    hc.getVert_injOn' (by change a ≤ c.length - 1; omega)
      (by change b ≤ c.length - 1; omega) he
  by_cases hl : k + 1 = c.length
  · rw [show c.getVert (k + 1) = c.getVert 0 from
        (congrArg c.getVert hl).trans (c.getVert_length.trans c.getVert_zero.symm)] at he
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inr (Or.inr (Or.inr ⟨(inj (by omega) hj h₂).symm, by
        rw [← inj hk hi h₁, hl]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(inj (by omega) hi h₂).symm, by
        rw [← inj hk hj h₁, hl]⟩))
  · rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by rw [← inj hk hi h₁, ← inj (by omega) hj h₂])
    · exact Or.inr (Or.inl (by rw [← inj hk hj h₁, ← inj (by omega) hi h₂]))

private theorem no_long_cycle_from_terminal {n cs} (hs : Separated cs) {v : V n cs}
    (c : (graph n cs).Walk v v) (hc : c.IsCycle) (hl : 6 ≤ c.length)
    (hn : c.IsChordless) (hv : n ≤ index v) : False := by
  let w : ℕ → V n cs := c.getVert
  let l := c.length
  have hL : 6 ≤ l := hl
  have w0 : w 0 = v := c.getVert_zero
  have term0 : n ≤ index (w 0) := w0.symm ▸ hv
  have ne {i j : ℕ} (hi : i < l) (hj : j < l) (hij : i ≠ j) : w i ≠ w j :=
    fun h => hij (hc.getVert_injOn' (by change i ≤ l - 1; omega)
      (by change j ≤ l - 1; omega) h)
  have step {i : ℕ} (hi : i < l) : (graph n cs).Adj (w i) (w (i + 1)) :=
    c.adj_getVert_succ hi
  have last : (graph n cs).Adj (w (l - 1)) (w 0) := by
    have h := step (i := l - 1) (by omega)
    have hend : w l = w 0 := c.getVert_length.trans w0.symm
    simpa only [show l - 1 + 1 = l by omega, hend] using h
  have near {i j : ℕ} (hi : i < l) (hj : j < l)
      (h : (graph n cs).Adj (w i) (w j)) :
      i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = l) ∨ (j = 0 ∧ i + 1 = l) :=
    adjacent_positions hc hn hi hj h
  have parts {i j k : ℕ} (h₁ : (graph n cs).Adj (w i) (w j))
      (h₂ : (graph n cs).Adj (w j) (w k)) : part (w i) = part (w k) := by
    have := adj_parts h₁
    have := adj_parts h₂
    have := part_lt (w i)
    have := part_lt (w j)
    have := part_lt (w k)
    omega
  have uniqueMate {i j k : ℕ} (hi : n ≤ index (w i)) (hj : n ≤ index (w j))
      (hk : n ≤ index (w k)) (hij : (graph n cs).Adj (w i) (w j))
      (hjk : (graph n cs).Adj (w j) (w k)) : w i = w k := by
    exact vertex_eq (((term_adj hi hj).mp hij).2.trans ((term_adj hj hk).mp hjk).2)
      (parts hij hjk)
  have step01 : (graph n cs).Adj (w 0) (w 1) := step (by omega)
  have step12 : (graph n cs).Adj (w 1) (w 2) := step (by omega)
  have step23 : (graph n cs).Adj (w 2) (w 3) := step (by omega)
  have step34 : (graph n cs).Adj (w 3) (w 4) := step (by omega)
  have core1 : index (w 1) < n := by
    by_contra! h₁
    have h₂ : index (w 2) < n := by
      by_contra! h₂
      exact ne (by omega) (by omega) (by omega) (uniqueMate (by omega) h₁ h₂ step01 step12)
    have he : index (w (l - 1)) < n := by
      by_contra! he
      exact ne (by omega) (by omega) (by omega) (uniqueMate he (by omega) h₁ last step01)
    have hne : part (w 2) ≠ part (w (l - 1)) := by
      rw [← parts step01 step12]
      exact adj_parts last.symm
    have := near (by omega) (by omega) (core_adj h₂ he hne)
    omega
  have coreLast : index (w (l - 1)) < n := by
    by_contra! he
    have pred : (graph n cs).Adj (w (l - 2)) (w (l - 1)) := by
      simpa only [show l - 2 + 1 = l - 1 by omega] using step (i := l - 2) (by omega)
    have hp : index (w (l - 2)) < n := by
      by_contra! hp
      exact ne (by omega) (by omega) (by omega) (uniqueMate hp he (by omega) pred last)
    have hne : part (w (l - 2)) ≠ part (w 1) := by
      rw [parts pred last]
      exact adj_parts step01
    have := near (by omega) (by omega) (core_adj hp core1 hne)
    omega
  have term2 : n ≤ index (w 2) := by
    by_contra! h₂
    have hne : part (w 2) ≠ part (w (l - 1)) := by
      rw [parts last step01]
      exact (adj_parts step12).symm
    have := near (by omega) (by omega) (core_adj h₂ coreLast hne)
    omega
  have core3 : index (w 3) < n := by
    by_contra! h₃
    have h₄ : index (w 4) < n := by
      by_contra! h₄
      exact ne (by omega) (by omega) (by omega) (uniqueMate term2 h₃ h₄ step23 step34)
    have hne : part (w 1) ≠ part (w 4) := by
      rw [← parts step23 step34]
      exact adj_parts step12
    have := near (by omega) (by omega) (core_adj core1 h₄ hne)
    omega
  have b1 := parts last step01
  have b3 := parts step12 step23
  have a₀ := (cross_adj core1 term0).mp step01.symm
  have a₁ := (cross_adj coreLast term0).mp last
  have a₂ := (cross_adj core1 term2).mp step12
  have a₃ := (cross_adj core3 term2).mp step23.symm
  have h₁ : index (w 1) ≠ index (w (l - 1)) :=
    fun h => ne (by omega) (by omega) (by omega) (vertex_eq h b1.symm)
  have h₃ : index (w 1) ≠ index (w 3) :=
    fun h => ne (by omega) (by omega) (by omega) (vertex_eq h b3)
  have hlast : index (w (l - 1)) ∈ choices cs (index (w 0) - n) (part (w 1)) := by
    rw [← b1]
    exact a₁.2
  have hthird : index (w 3) ∈ choices cs (index (w 2) - n) (part (w 1)) := by
    rw [b3]
    exact a₃.2
  have he : index (w 0) - n = index (w 2) - n :=
    hs _ _ _ _ _ _ h₁ h₃ a₀.2 hlast a₂.2 hthird
  have hi : index (w 0) = index (w 2) := by
    have h0 := Nat.sub_add_cancel term0
    have h2 := Nat.sub_add_cancel term2
    omega
  exact ne (by omega) (by omega) (by omega) (vertex_eq hi (parts step01 step12))

private theorem graph_chordal {n cs} (hs : Separated cs) : IsChordalBipartite (graph n cs) := by
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => ⟨part v, part_lt v⟩)
    (fun h => fun he => adj_parts h (congrArg Fin.val he))⟩, ?_⟩
  intro v c hc hl
  by_contra h
  have hn : c.IsChordless := fun e he => h ⟨e, he⟩
  by_cases ht : ∃ u ∈ c.support, n ≤ index u
  · obtain ⟨u, hu, h⟩ := ht
    let p := c.rotate u hu
    have hp : p.IsChordless := SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
      fun x y hx hy hadj => (c.rotate_edges u hu).perm.mem_iff.mpr
        (hn.mem_edges (by simpa [p] using hx) (by simpa [p] using hy) hadj)
    exact no_long_cycle_from_terminal hs p (by simpa [p] using hc) (by simpa [p] using hl) hp h
  · have hcore (i : ℕ) : index (c.getVert i) < n := by
      by_contra! hi
      exact ht ⟨_, c.getVert_mem_support _, hi⟩
    have h₀ : part (c.getVert 0) ≠ part (c.getVert 1) :=
      adj_parts (c.adj_getVert_succ (i := 0) (by omega))
    have h₁ : part (c.getVert 1) ≠ part (c.getVert 2) :=
      adj_parts (c.adj_getVert_succ (i := 1) (by omega))
    have h₂ : part (c.getVert 2) ≠ part (c.getVert 3) :=
      adj_parts (c.adj_getVert_succ (i := 2) (by omega))
    have p₀ := part_lt (c.getVert 0)
    have p₁ := part_lt (c.getVert 1)
    have p₂ := part_lt (c.getVert 2)
    have p₃ := part_lt (c.getVert 3)
    have hne : part (c.getVert 0) ≠ part (c.getVert 3) := by omega
    have ha := core_adj (hcore 0) (hcore 3) hne
    have := adjacent_positions hc hn (by omega) (by omega) ha
    omega


private theorem terminals_lt {n cs} (hn : 0 < n) {t : ℕ} (ht : t ∈ terminals n cs) :
    t < 2 * (n + cs.length) := by
  simp only [terminals, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with h | h | ⟨i, hi, h⟩ <;> omega

private theorem edges_nodup (n : ℕ) (cs : List Condition) : (edges n cs).Nodup := by
  apply List.Nodup.map edge_injective
  exact ((List.nodup_range.product List.nodup_range).filter _)

private theorem built_wellFormed {n cs} (hn : 0 < n) (hs : Separated cs) :
    WellFormed (build n cs) := by
  have form {e : Edge} (h : e ∈ edges n cs) :
      ∃ x y, e = edge (x, y) ∧ x < n + cs.length ∧ y < n + cs.length := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := List.mem_map.mp h
    exact ⟨x, y, rfl, (mem_edges.mp h).1, (mem_edges.mp h).2.1⟩
  refine ⟨⟨edges_nodup n cs, ?_, ?_, ?_, fun _ => terminals_lt hn⟩,
    ?_, graph_chordal hs, by dsimp [build]; omega, by dsimp [build]; omega⟩
  · intro e h
    obtain ⟨x, y, rfl, hx, hy⟩ := form h
    change 2*x < 2*(n+cs.length) ∧ 2*y+1 < 2*(n+cs.length) ∧ 2*x ≠ 2*y+1 ∧ 0 < 1
    omega
  · intro e he f hf h
    obtain ⟨a, b, rfl, _, _⟩ := form he
    obtain ⟨c, d, rfl, _, _⟩ := form hf
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ (Prod.ext h₂ rfl)
    · change 2 * a = 2 * d + 1 at h₁
      omega
  · change (terminals n cs).Nodup
    have h : ∀ t ∈ (List.range (2 * cs.length)).map (2 * n + ·), 2 * n ≤ t := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      omega
    have h₀ : 0 ∉ (List.range (2 * cs.length)).map (2 * n + ·) := fun he => by
      have := h _ he
      omega
    have h₁ : 1 ∉ (List.range (2 * cs.length)).map (2 * n + ·) := fun he => by
      have := h _ he
      omega
    simp [terminals, h₀, h₁, List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) List.nodup_range]
  · intro e he
    obtain ⟨_, _, rfl, _, _⟩ := form he
    rfl

private def Hits (n : ℕ) (cs : List Condition) (a : ℕ → ℕ) : Prop :=
  ∀ j < cs.length, ∃ i b, i < n ∧ b < 2 ∧ i ∈ choices cs j b ∧ (i = 0 ∨ a i = b)

private theorem adj_of_edge {n cs} {E : List Edge} {u v : V n cs}
    (hu : part u = 0) (hv : part v = 1) (he : edge (index u, index v) ∈ E) :
    (SteinerTree.Graph (build n cs) E).Adj u v := by
  refine adj_list.mpr ⟨fun h => by simp [h, hv] at hu, _, he, Or.inl ⟨?_, ?_⟩⟩
  · change 2 * (u.val / 2) = u.val
    unfold part at hu
    omega
  · change 2 * (v.val / 2) + 1 = v.val
    unfold part at hv
    omega

private theorem adj_mono {i : SteinerTreeInstance} {E T : List Edge} (h : T ⊆ E) :
    SteinerTree.Graph i T ≤ SteinerTree.Graph i E := by
  intro u v ha
  obtain ⟨hne, e, he, hp⟩ := adj_list.mp ha
  exact adj_list.mpr ⟨hne, e, h he, hp⟩

private theorem weightSum_eq_length {n cs} {T : List Edge} (h : T ⊆ edges n cs) :
    (T.map fun e => e.2.2).sum = T.length := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp (h (List.mem_cons_self ..))
    simp [edge, ih (fun _ he => h (List.mem_cons_of_mem _ he)), Nat.add_comm]

open Classical in
private theorem feasible_of_hits {n cs} (hn : 0 < n) {a : ℕ → ℕ}
    (hh : Hits n cs a) :
    SteinerTreeFeasible (toEdgeBudget (build n cs)) := by
  choose i b hb hpart hchoice hsel using hh
  let varEdge (k : ℕ) := if a (k+1) = 0 then edge (k+1, 0) else edge (0, k+1)
  let attach (j : Fin cs.length) :=
    if b j.val j.isLt = 0 then edge (i j.val j.isLt, n + j.val)
      else edge (n + j.val, i j.val j.isLt)
  let inner (j : Fin cs.length) := edge (n + j.val, n + j.val)
  let L := edge (0, 0) :: (List.range (n-1)).map varEdge ++
    (List.ofFn attach ++ List.ofFn inner)
  let T := (edges n cs).filter fun e => decide (e ∈ L)
  have hvar {k : ℕ} (hk : k < n-1) : varEdge k ∈ L := by
    apply List.mem_cons_of_mem
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  have hatt (j : Fin cs.length) : attach j ∈ L := by
    simp only [L, List.mem_cons, List.mem_append]
    have hm : attach j ∈ List.ofFn attach := List.mem_ofFn.mpr ⟨j, rfl⟩
    tauto
  have hinn (j : Fin cs.length) : inner j ∈ L := by
    simp only [L, List.mem_cons, List.mem_append]
    have hm : inner j ∈ List.ofFn inner := List.mem_ofFn.mpr ⟨j, rfl⟩
    tauto
  have hsub : T.Sublist (edges n cs) := List.filter_sublist
  have hmem {e} (he : e ∈ edges n cs) (hl : e ∈ L) : e ∈ T := by simp [T, he, hl]
  have hTlen : T.length ≤ n + 2 * cs.length := by
    have hnodes := (edges_nodup n cs).sublist hsub
    have hs : T.toFinset ⊆ L.toFinset := by
      intro e he
      exact List.mem_toFinset.mpr (by simpa using (List.mem_filter.mp
        (List.mem_toFinset.mp he : e ∈ T)).2)
    have hsize := (Finset.card_le_card hs).trans L.toFinset_card_le
    rw [List.toFinset_card_of_nodup hnodes] at hsize
    simp only [L, List.length_cons, List.length_append, List.length_map, List.length_range,
      List.length_ofFn] at hsize
    omega
  let v (k p : ℕ) (hk : k < n + cs.length) (hp : p < 2) := vertex n cs k p hk hp
  let G := SteinerTree.Graph (build n cs) T
  let root := v 0 0 (by omega) (by decide)
  let other := v 0 1 (by omega) (by decide)
  have fromOther : G.Reachable other root := by
    apply Adj.reachable
    apply Adj.symm
    apply adj_of_edge (by simp [root, v]) (by simp [other, v])
    simp only [root, other, v, index_vertex]
    apply hmem
    · exact mem_edges.mpr ⟨by omega, by omega, by simp [linked, hn]⟩
    · simp [L]
  have fromCore {k p : ℕ} (hk : k < n) (hp : p < 2) (hkp : k = 0 ∨ a k = p) :
      G.Reachable (v k p (by omega) hp) root := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · interval_cases p
      · exact .refl _
      · exact fromOther
    · have h := hvar (k := k-1) (by omega)
      have hk' : k-1+1 = k := by omega
      have heq := hkp.resolve_left hpos.ne'
      simp only [varEdge, hk', heq] at h
      interval_cases p
      · have he : edge (k, 0) ∈ T :=
          hmem (mem_edges.mpr ⟨by omega, by omega, by simp [linked, hk, hn]⟩) (by simpa using h)
        have hadj : G.Adj (v k 0 (by omega) (by decide)) other :=
          adj_of_edge (by simp [v]) (by simp [v, other]) (by simpa [v, other] using he)
        exact hadj.reachable.trans fromOther
      · have he : edge (0, k) ∈ T :=
          hmem (mem_edges.mpr ⟨by omega, by omega, by simp [linked, hk, hn]⟩) (by simpa using h)
        have hadj : G.Adj root (v k 1 (by omega) (by decide)) :=
          adj_of_edge (by simp [v, root]) (by simp [v]) (by simpa [v, root] using he)
        exact hadj.symm.reachable
  have fromPair (j : Fin cs.length) (p : ℕ) (hp : p < 2) :
      G.Reachable (v (n+j.val) p (by omega) hp) root := by
    let k := i j.val j.isLt
    let q := b j.val j.isLt
    have hk : k < n := hb _ _
    have hq : q < 2 := hpart _ _
    have hch : k ∈ choices cs j.val q := hchoice _ _
    have hr := fromCore hk hq (hsel _ _)
    let left := v (n+j.val) 0 (by omega) (by decide)
    let right := v (n+j.val) 1 (by omega) (by decide)
    have mate : G.Adj left right := by
      apply adj_of_edge (by simp [left, v]) (by simp [right, v])
      simpa [left, right, v] using hmem
        (mem_edges.mpr ⟨by omega, by omega, by simp [linked]⟩) (hinn j)
    have both : G.Reachable left root ∧ G.Reachable right root := by
      have h := hatt j
      change (if q = 0 then edge (k, n + j.val) else edge (n + j.val, k)) ∈ L at h
      interval_cases q
      · have he : edge (k, n+j.val) ∈ T :=
          hmem (mem_edges.mpr ⟨by omega, by omega, by
            simp [linked, hk, hch]⟩) (by simpa using h)
        have hadj : G.Adj (v k 0 (by omega) (by decide)) right :=
          adj_of_edge (by simp [v]) (by simp [v, right]) (by simpa [v, right] using he)
        have rr := hadj.symm.reachable.trans hr
        exact ⟨mate.reachable.trans rr, rr⟩
      · have he : edge (n+j.val, k) ∈ T :=
          hmem (mem_edges.mpr ⟨by omega, by omega, by
            simp [linked, hk, hch]⟩) (by simpa using h)
        have hadj : G.Adj left (v k 1 (by omega) (by decide)) :=
          adj_of_edge (by simp [v, left]) (by simp [v]) (by simpa [v, left] using he)
        have rr := hadj.reachable.trans hr
        exact ⟨rr, mate.symm.reachable.trans rr⟩
    interval_cases p
    · exact both.1
    · exact both.2
  have reach (u : V n cs) (h : u.val ∈ terminals n cs) : G.Reachable u root := by
    rcases mem_terminals.mp h with hu | hu
    · have h' := fromCore (k := index u) (p := part u) (hu ▸ hn) (part_lt u) (Or.inl hu)
      have he : v (index u) (part u) (by have := index_lt u; omega) (part_lt u) = u :=
        vertex_eq (by simp [v]) (by simp [v])
      exact he ▸ h'
    · let j : Fin cs.length := ⟨index u - n, by have := index_lt u; omega⟩
      have he : n + j.val = index u := by dsimp [j]; omega
      have h' := fromPair j (part u) (part_lt u)
      have hu' : v (n + j.val) (part u) (by omega) (part_lt u) = u :=
        vertex_eq (by simp [v, he]) (by simp [v])
      exact hu' ▸ h'
  refine ⟨T, hsub, ?_, fun _ => terminals_lt hn, fun x hx hx' y hy hy' => ?_⟩
  · rw [weightSum_eq_length hsub.subset]
    change T.length ≤ n + 1 + 2 * cs.length - 1
    omega
  · exact (reach ⟨x, hx'⟩ hx).trans (reach ⟨y, hy'⟩ hy).symm

private theorem exists_adj_across {W : Type} {G : SimpleGraph W}
    {u v : W} (p : G.Walk u v) {P : W → Prop} (hu : P u) (hv : ¬ P v) :
    ∃ a b, P a ∧ ¬ P b ∧ G.Adj a b := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h p ih =>
    by_cases hy : P y
    · exact ih hy hv
    · exact ⟨x, y, hu, hy, h⟩

open Classical in
private theorem component_size {n cs} {T : List Edge}
    (C : (SteinerTree.Graph (build n cs) T).ConnectedComponent) :
    Nat.card C ≤ T.length + 1 := by
  let f := Sym2.map (fun x : C => x.val.val)
  have hi : Function.Injective f :=
    Sym2.map.injective (Fin.val_injective.comp Subtype.val_injective)
  let L := (T.map fun e => s(e.1, e.2.1)).toFinset
  have hsub : f '' C.toSimpleGraph.edgeSet ⊆ (L : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h u v =>
      have ha : (SteinerTree.Graph (build n cs) T).Adj u.val v.val :=
        C.toSimpleGraph_hom.map_rel' (C.toSimpleGraph.mem_edgeSet.mp he)
      obtain ⟨_, z, hz, h⟩ := adj_list.mp ha
      apply List.mem_toFinset.mpr
      refine List.mem_map.mpr ⟨z, hz, ?_⟩
      exact Sym2.eq_iff.mpr h
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at h
  have hC := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hL : L.card ≤ T.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
  omega

private def Forces (n : ℕ) (cs : List Condition) : Prop :=
  ∀ i, 0 < i → i < n → ∃ j < cs.length, choices cs j 0 = [i] ∧ choices cs j 1 = [i]

open Classical in
private theorem hits_of_feasible {n cs} (hn : 0 < n) (hf : Forces n cs)
    (h : SteinerTreeFeasible (toEdgeBudget (build n cs))) :
    ∃ a : ℕ → ℕ, (∀ i, a i < 2) ∧ Hits n cs a := by
  obtain ⟨T, hsub, hcost, _, hreach⟩ := h
  let G := SteinerTree.Graph (build n cs) T
  let root := vertex n cs 0 0 (by omega) (by decide)
  let C := G.connectedComponentMk root
  have rootmem : root ∈ C := rfl
  have inC (v : V n cs) (hv : v.val ∈ terminals n cs) : v ∈ C := by
    have h := hreach root.val (by simp [toEdgeBudget, root, vertex, terminals])
      root.isLt v.val hv v.isLt
    exact (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound h).symm
  have hit (j : ℕ) (hj : j < cs.length) :
      ∃ v : C, index v.val < n ∧ index v.val ∈ choices cs j (part v.val) := by
    let w := vertex n cs (n+j) 0 (by omega) (by decide)
    have hw : w ∈ C := inC w (mem_terminals.mpr (Or.inr (by simp [w])))
    obtain ⟨p⟩ := C.reachable_toSimpleGraph hw rootmem
    have hroot : index root ≠ n+j := by simp [root]; omega
    obtain ⟨u, v, hu, hv, hadj⟩ := exists_adj_across p (P := fun u : C => index u.val = n+j)
      (index_vertex (hi := by omega) (hb := by decide)) hroot
    have ha : (graph n cs).Adj u.val v.val :=
      adj_mono hsub.subset (C.toSimpleGraph_hom.map_rel' hadj)
    have hc : index v.val < n := by
      by_contra! h
      exact hv ((term_adj (by omega) h).mp ha |>.2.symm.trans hu)
    have := (cross_adj hc (by omega)).mp ha.symm
    exact ⟨v, hc, by simpa [hu] using this.2⟩
  have pickExists (i : ℕ) (hi : i < n) :
      ∃ (b : ℕ) (hb : b < 2), (i = 0 → b = 0) ∧
        vertex n cs i b (by omega) hb ∈ C := by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact ⟨0, by decide, fun _ => rfl, rootmem⟩
    obtain ⟨j, hj, h₀, h₁⟩ := hf i hi' hi
    obtain ⟨v, hv, hm⟩ := hit j hj
    have hpart := part_lt v.val
    have hindex : index v.val = i := by
      interval_cases eq : part v.val
      · simpa [eq, h₀] using hm
      · simpa [eq, h₁] using hm
    refine ⟨part v.val, hpart, fun he => (hi'.ne' he).elim, ?_⟩
    have he : vertex n cs i (part v.val) (by omega) hpart = v.val :=
      vertex_eq (by simpa using hindex.symm) (by simp)
    exact he.symm ▸ v.property
  choose b hlt hb using pickExists
  let a (i : ℕ) := if h : i < n then b i h else 0
  have ha (i : ℕ) (hi : i < n) : a i < 2 := by simpa [a, hi] using hlt i hi
  have ha0 : a 0 = 0 := by simpa [a, hn] using (hb 0 hn).1 rfl
  have av (i : ℕ) (hi : i < n) :
      vertex n cs i (a i) (by omega) (ha i hi) ∈ C := by
    simpa [a, hi] using (hb i hi).2
  let K := n + 1 + 2 * cs.length
  let f (j : Fin K) : C :=
    if hj : j.val < n then
      ⟨vertex n cs j.val (a j.val) (by omega) (ha _ hj), av _ hj⟩
    else if he : j.val = n then
      ⟨vertex n cs 0 1 (by omega) (by decide), inC _ (by simp [vertex, terminals])⟩
    else
      have hl : j.val < n + 1 + 2 * cs.length := j.isLt
      let v : V n cs := ⟨2 * n + (j.val - (n+1)), by omega⟩
      ⟨v, inC _ (by apply mem_terminals.mpr; right; unfold index; dsimp [v]; omega)⟩
  have decode (j : Fin K) :
      j.val = if index (f j).val = 0 ∧ part (f j).val = 1 then n
        else if index (f j).val < n then index (f j).val
        else n + 1 + ((f j).val.val - 2 * n) := by
    by_cases hj : j.val < n
    · simp only [f, dite_eq_left hj, index_vertex, part_vertex, ite_eq_left hj]
      by_cases hz : j.val = 0
      · simp [hz, ha0]
      · simp [hz]
    · by_cases he : j.val = n
      · simp [f, he]
      · have hval : (f j).val.val = 2 * n + (j.val - (n + 1)) := by simp [f, hj, he]
        have hidx : n ≤ index (f j).val := by unfold index; rw [hval]; omega
        have hnz : index (f j).val ≠ 0 := by omega
        simp only [hnz, false_and, ite_false, ite_eq_right hidx.not_gt, hval]
        omega
  have hi : Function.Injective f := by
    intro j k he
    apply Fin.ext
    rw [decode j, decode k, he]
  rw [weightSum_eq_length hsub.subset] at hcost
  change T.length ≤ n + 1 + 2 * cs.length - 1 at hcost
  have hK : Fintype.card C ≤ K := by
    have := component_size C
    rw [Nat.card_eq_fintype_card] at this
    unfold K
    omega
  have surj : Function.Surjective f := by
    by_contra hs
    have ht := Fintype.card_lt_of_injective_not_surjective f hi hs
    rw [Fintype.card_fin] at ht
    omega
  refine ⟨a, fun i => ?_, fun j hj => ?_⟩
  · by_cases hi : i < n
    · exact ha i hi
    · simp [a, hi]
  obtain ⟨v, hv, hm⟩ := hit j hj
  refine ⟨index v.val, part v.val, hv, part_lt _, hm, ?_⟩
  by_cases hz : index v.val = 0
  · exact Or.inl hz
  right
  obtain ⟨k, rfl⟩ := surj v
  unfold f at hz hv ⊢
  split_ifs at hz hv ⊢ with h₁ h₂
  · simp
  · simp at hz
  · change (2*n + (k.val - (n+1))) / 2 < n at hv
    omega

private abbrev Occurrence := ℕ × (ℕ × Bool)

private def occurrences (φ : CNF) : List Occurrence :=
  φ.zipIdx.flatMap fun (c, j) => c.map fun l => (j, l)

private def agreement (p : (Occurrence × ℕ) × (Occurrence × ℕ)) : Condition :=
  if p.1.1.2.1 = p.2.1.2.1 then ([p.1.2 + 1], [p.2.2 + 1]) else ([0], [])

private def clauseChoices (os : List Occurrence) (j : ℕ) (b : Bool) : List ℕ :=
  os.zipIdx.flatMap fun (o, i) => if o.1 = j ∧ o.2.2 = b then [i+1] else []

private def conditions (φ : CNF) : List Condition :=
  let os := occurrences φ
  ((List.range φ.length).map fun j => (clauseChoices os j true, clauseChoices os j false)) ++
    ((os.zipIdx.product os.zipIdx).map agreement)

private theorem mem_clauseChoices {os : List Occurrence} {j i : ℕ} {b : Bool} :
    i ∈ clauseChoices os j b ↔
      ∃ (k : ℕ) (hk : k < os.length), i = k+1 ∧ os[k].1 = j ∧ os[k].2.2 = b := by
  simp only [clauseChoices, List.mem_flatMap, List.exists_mem_zipIdx']
  constructor
  · rintro ⟨k, hk, hm⟩
    split at hm
    · rename_i h
      exact ⟨k, hk, by simpa using hm, h.1, h.2⟩
    · simp at hm
  · rintro ⟨k, hk, rfl, h₁, h₂⟩
    exact ⟨k, hk, by simp [h₁, h₂]⟩

private theorem mem_occurrences {φ : CNF} {j : ℕ} {l : ℕ × Bool} :
    (j, l) ∈ occurrences φ ↔ ∃ hj : j < φ.length, l ∈ φ[j] := by
  simp only [occurrences, List.mem_flatMap, List.exists_mem_zipIdx']
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, a, ha, rfl, rfl⟩
    exact ⟨hk, ha⟩
  · rintro ⟨hk, h⟩
    exact ⟨j, hk, l, h, rfl, rfl⟩

private theorem choices_clause {φ : CNF} {j b : ℕ} (hj : j < φ.length) :
    choices (conditions φ) j b = clauseChoices (occurrences φ) j (decide (b = 0)) := by
  unfold choices conditions
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map,
    List.getElem?_range hj]
  by_cases hb : b = 0 <;> simp [hb]

private theorem choices_agreement {φ : CNF} {j : ℕ} (hj : φ.length ≤ j) :
    ∃ c : Condition, choices (conditions φ) j 0 = c.1 ∧
      (∀ b, b ≠ 0 → choices (conditions φ) j b = c.2) ∧
      (∀ x y, x ∈ c.1 → y ∈ c.1 → x = y) ∧
      (∀ x y, x ∈ c.2 → y ∈ c.2 → x = y) := by
  unfold choices conditions
  rw [List.getElem?_append_right (by simpa using hj), List.length_map, List.length_range,
    List.getElem?_map]
  cases h : ((occurrences φ).zipIdx.product (occurrences φ).zipIdx)[j-φ.length]? with
  | none => exact ⟨([], []), rfl, fun b hb => by simp [hb], by simp, by simp⟩
  | some p =>
    refine ⟨agreement p, rfl, fun b hb => by simp [hb], ?_⟩
    unfold agreement
    split_ifs <;> simp

private theorem conditions_separated (φ : CNF) : Separated (conditions φ) := by
  intro j k b x y z hxy hxz hx hy hx' hz
  have hcl {j y : ℕ} (hxy : x ≠ y) (hx : x ∈ choices (conditions φ) j b)
      (hy : y ∈ choices (conditions φ) j b) : j < φ.length := by
    by_contra! hj
    obtain ⟨p, h₀, h₁, hp₀, hp₁⟩ := choices_agreement hj
    apply hxy
    by_cases h : b = 0
    · subst b
      exact hp₀ _ _ (h₀ ▸ hx) (h₀ ▸ hy)
    · exact hp₁ _ _ (h₁ b h ▸ hx) (h₁ b h ▸ hy)
  rw [choices_clause (hcl hxy hx hy)] at hx
  rw [choices_clause (hcl hxz hx' hz)] at hx'
  obtain ⟨r, hr, rfl, he, _⟩ := mem_clauseChoices.mp hx
  obtain ⟨s, hs, heq, he', _⟩ := mem_clauseChoices.mp hx'
  obtain rfl : r = s := by omega
  exact he.symm.trans he'

private theorem agreement_condition {φ : CNF} {i k : ℕ}
    (hi : i < (occurrences φ).length) (hk : k < (occurrences φ).length)
    (he : (occurrences φ)[i].2.1 = (occurrences φ)[k].2.1) :
    ∃ j < (conditions φ).length, choices (conditions φ) j 0 = [i+1] ∧
      choices (conditions φ) j 1 = [k+1] := by
  let os := occurrences φ
  have hmem (r : ℕ) (hr : r < os.length) : (os[r], r) ∈ os.zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨r, by simpa using hr, ?_⟩
    simp [List.getElem_zipIdx]
  have hm : ([i+1], [k+1]) ∈ (conditions φ) := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨((os[i], i), (os[k], k)), List.mem_product.mpr ⟨hmem _ hi, hmem _ hk⟩, ?_⟩
    simp [agreement, os, he]
  obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.mp hm
  exact ⟨j, hj, by simp [choices, List.getElem?_eq_getElem hj, hjc],
    by simp [choices, List.getElem?_eq_getElem hj, hjc]⟩

private theorem conditions_forces (φ : CNF) : Forces ((occurrences φ).length + 1) (conditions φ) :=
  fun i hi hlt => by
    have h : i-1 < (occurrences φ).length := by omega
    obtain ⟨j, hj, h₀, h₁⟩ := agreement_condition (φ := φ) h h rfl
    refine ⟨j, hj, ?_, ?_⟩
    · simpa [show i-1+1 = i by omega] using h₀
    · simpa [show i-1+1 = i by omega] using h₁

private def instanceOf (φ : CNF) : SteinerTreeInstance :=
  build ((occurrences φ).length+1) (conditions φ)

open Classical in
private theorem feasible_iff_sat (φ : CNF) :
    SteinerTreeFeasible (toEdgeBudget (instanceOf φ)) ↔ ∃ v, φ.Satisfies v := by
  let os := occurrences φ
  let cs := conditions φ
  let n := os.length + 1
  have hn : 0 < n := Nat.succ_pos _
  constructor
  · intro h
    obtain ⟨a, ha, hh⟩ := hits_of_feasible hn (conditions_forces φ) h
    have same {i k : ℕ} (hi : i < os.length) (hk : k < os.length)
        (he : os[i].2.1 = os[k].2.1) : a (i+1) = a (k+1) := by
      have directed {i k : ℕ} (hi : i < os.length) (hk : k < os.length)
          (he : os[i].2.1 = os[k].2.1) : a (i+1) = 0 ∨ a (k+1) = 1 := by
        obtain ⟨j, hj, h₀, h₁⟩ := agreement_condition (φ := φ) hi hk he
        obtain ⟨r, b, _, hb, hm, hs⟩ := hh j hj
        interval_cases b
        · rw [h₀, List.mem_singleton] at hm
          exact Or.inl ((hm ▸ hs).resolve_left (by omega))
        · rw [h₁, List.mem_singleton] at hm
          exact Or.inr ((hm ▸ hs).resolve_left (by omega))
      have := directed hi hk he
      have := directed hk hi he.symm
      have := ha (i+1)
      have := ha (k+1)
      omega
    let has (x : ℕ) := ∃ k : Fin os.length, os[k].2.1 = x
    let v (x : ℕ) : Bool := if h : has x then decide (a (h.choose.val+1) = 0) else false
    have v_spec (k : ℕ) (hk : k < os.length) :
        v os[k].2.1 = decide (a (k+1) = 0) := by
      have h : has os[k].2.1 := ⟨⟨k, hk⟩, rfl⟩
      simp only [v, dite_eq_left h, same h.choose.isLt hk h.choose_spec]
    refine ⟨v, ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hj' : j < cs.length := by
      unfold cs conditions
      simp only [List.length_append, List.length_map, List.length_range]
      omega
    obtain ⟨i, b, _, hb, hm, hs⟩ := hh j hj'
    rw [choices_clause hj] at hm
    obtain ⟨k, hk, rfl, hk₁, hk₂⟩ := mem_clauseChoices.mp hm
    have htag : os[k].1 = j := hk₁
    have hm' : (j, os[k].2) ∈ os := by
      rw [← htag]
      exact List.getElem_mem hk
    have hval := hs.resolve_left (by omega)
    refine ⟨os[k].2, (mem_occurrences.mp hm').choose_spec, ?_⟩
    change v os[k].2.1 = os[k].2.2
    rw [v_spec k hk, hval]
    exact hk₂.symm
  · rintro ⟨v, hv⟩
    let a (i : ℕ) : ℕ := if v (os[i-1]?.getD (0, 0, false)).2.1 then 0 else 1
    have aval (k : ℕ) (hk : k < os.length) :
        a (k+1) = if v os[k].2.1 then 0 else 1 := by
      simp [a, List.getElem?_eq_getElem hk]
    apply feasible_of_hits hn (a := a)
    change Hits n cs a
    intro j hj
    by_cases hc : j < φ.length
    · obtain ⟨l, hm, hval⟩ := hv _ (List.getElem_mem hc)
      have ho : (j,l) ∈ os := mem_occurrences.mpr ⟨hc, hm⟩
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ho
      have h₁ : os[k].1 = j := congrArg Prod.fst he
      have h₂ : os[k].2 = l := congrArg Prod.snd he
      let b : ℕ := if l.2 then 0 else 1
      have hb : b < 2 := by unfold b; split <;> decide
      have hb' : decide (b = 0) = l.2 := by cases h : l.2 <;> simp [b, h]
      refine ⟨k+1, b, by dsimp [n]; omega, hb, ?_, Or.inr ?_⟩
      · rw [choices_clause hc, hb']
        exact mem_clauseChoices.mpr ⟨k, hk, rfl, h₁, congrArg Prod.snd h₂⟩
      · rw [aval k hk, h₂]
        have hl : v l.1 = l.2 := hval
        simp [b, hl]
    · have hm : cs[j] ∈ (os.zipIdx.product os.zipIdx).map agreement := by
        dsimp only [cs, conditions] at hj ⊢
        rw [List.getElem_append_right (by simpa using hc)]
        exact List.getElem_mem _
      obtain ⟨⟨⟨x, i⟩, ⟨y, k⟩⟩, hp, hpe⟩ := List.mem_map.mp hm
      obtain ⟨hx, hy⟩ := List.mem_product.mp hp
      obtain ⟨i', hi, he⟩ := List.exists_mem_zipIdx'.mp (show ∃ x' ∈ os.zipIdx, x' = (x,i)
        from ⟨_, hx, rfl⟩)
      obtain ⟨k', hk, he'⟩ := List.exists_mem_zipIdx'.mp (show ∃ y' ∈ os.zipIdx, y' = (y,k)
        from ⟨_, hy, rfl⟩)
      obtain ⟨hex, hei⟩ := Prod.mk.inj he
      obtain ⟨hey, hek⟩ := Prod.mk.inj he'
      subst x
      subst y
      subst i'
      subst k'
      have c_spec (b : ℕ) : choices cs j b = if b = 0 then cs[j].1 else cs[j].2 := by
        simp [choices, List.getElem?_eq_getElem hj]
      by_cases he : os[i].2.1 = os[k].2.1
      · cases hx : v os[i].2.1
        · refine ⟨k+1, 1, by dsimp [n]; omega, by decide, ?_, Or.inr ?_⟩
          · simp [c_spec, ← hpe, agreement, he]
          · rw [aval k hk, ← he, hx]
            rfl
        · refine ⟨i+1, 0, by dsimp [n]; omega, by decide, ?_, Or.inr ?_⟩
          · simp [c_spec, ← hpe, agreement, he]
          · simp [aval i hi, hx]
      · exact ⟨0, 0, hn, by decide, by simp [c_spec, ← hpe, agreement, he], Or.inl rfl⟩

section PolynomialTime

open PolyRaw (fst snd const pair comp)
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
  [BitstringEncoding γ] [BitstringEncoding δ]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x + g x) :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x * g x) :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem rawSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x - g x) :=
  (hf.pair hg).comp BinaryNatArith.natSub_raw

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw (fun x => !(f x)) :=
  PolyRaw.boolOp (fun a _ => !a) hf (const false)

private theorem rawEmpty : PolyRaw (fun l : List α => l.isEmpty) := by
  refine ⟨fun x => [x.isEmpty], polyBit polyIsEmpty, ?_⟩
  rintro (_ | ⟨a, l⟩)
  · rfl
  · rw [PolyRaw.encode_cons]
    have hd : delimit (bitEncode a) ≠ [] := by
      have := length_delimit (bitEncode a)
      intro h
      simp [h] at this
    have hn : delimit (bitEncode a) ++ bitEncode l ≠ [] := fun h =>
      hd (List.append_eq_nil_iff.mp h).1
    simp only [List.isEmpty_eq_false_iff.mpr hn, List.isEmpty_cons, PolyRaw.encode_bool]

private theorem rawFilter {f : α → List β} {g : α → β → Bool} (hf : PolyRaw f)
    (hg : PolyRaw (fun p : α × β => g p.1 p.2)) :
    PolyRaw (fun x => (f x).filter (g x)) := by
  refine (PolyRaw.listFlatMap (f := fun x a => if g x a then [a] else [])
    hf (PolyRaw.ite hg (PolyRaw.singleton snd) PolyRaw.nil)).congr fun x => ?_
  generalize f x = l
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g x a <;> simp [h, ih]

private theorem rawAll {f : α → List β} {g : α → β → Bool} (hf : PolyRaw f)
    (hg : PolyRaw (fun p : α × β => g p.1 p.2)) :
    PolyRaw (fun x => (f x).all (g x)) := by
  refine ((rawFilter (g := fun x b => !(g x b)) hf (rawNot hg)).comp rawEmpty).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true]
  simp

private theorem rawContains {f : α → List ℕ} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => (f x).contains (g x)) := by
  have h := rawAll (g := fun x b => !decide (g x = b)) hf
    (rawNot (rawEq (fst.comp hg) (snd (α := α))))
  refine (rawNot h).congr fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private theorem rawGet (d : β) : PolyRaw (fun p : List β × ℕ => p.1[p.2]?.getD d) := by
  have head : PolyRaw (fun l : List β => l.headD d) := by
    refine ⟨fun x => if x.isEmpty then bitEncode d else firstFrame x,
      polyIte polyIsEmpty (polyConst _) polyFirstFrame, ?_⟩
    rintro (_ | ⟨b, l⟩)
    · rfl
    · have hd : (delimit (bitEncode b) ++ bitEncode l).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro he
        have := congrArg List.length he
        simp at this
      simpa only [PolyRaw.encode_cons, hd, Bool.false_eq_true, ite_false, List.headD_cons]
        using firstFrame_delimit (bitEncode b) (bitEncode l)
  refine (PolyRaw.dropTakeOne.comp head).congr fun ⟨l, i⟩ => ?_
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]
    conv_lhs => rw [List.drop_eq_getElem_cons h]
    rfl
  · have hi : l.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le hi, List.getElem?_eq_none hi]

private theorem rawProduct {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => (f x).product (g x)) := by
  exact PolyRaw.listFlatMap (f := fun x b => (g x).map (fun c => (b,c))) hf
    (PolyRaw.listMap (fst.comp hg) (pair (fst.comp snd) snd))

private theorem rawOccurrences : PolyRaw occurrences := by
  unfold occurrences
  exact PolyRaw.listFlatMapIdx PolyRaw.id (PolyRaw.listMap (snd.comp fst)
    (pair (fst.comp (snd.comp snd)) snd))

private theorem rawClauseChoices :
    PolyRaw (fun p : List Occurrence × ℕ × Bool => clauseChoices p.1 p.2.1 p.2.2) := by
  unfold clauseChoices
  let α := List Occurrence × ℕ × Bool
  let β := Occurrence × ℕ
  have oc : PolyRaw (fun p : α × β => p.2.1) := snd.comp fst
  have ctx : PolyRaw (fun p : α × β => p.1.2) := fst.comp snd
  have hi : PolyRaw (fun p : α × β => p.2.2+1) := (snd.comp snd).comp PolyRaw.succ
  have test := PolyRaw.boolOp (· && ·) (rawEq (oc.comp fst) (ctx.comp fst))
    (PolyRaw.boolOp (· == ·) (oc.comp (snd.comp snd)) (ctx.comp snd))
  exact PolyRaw.listFlatMap (fst.comp PolyRaw.zipIdx)
    ((PolyRaw.ite test (PolyRaw.singleton hi) PolyRaw.nil).congr fun p => by
      rcases p with ⟨ctx, o, i⟩
      simp [Bool.and_eq_true, beq_iff_eq])

private theorem rawConditions : PolyRaw conditions := by
  unfold conditions
  have os := rawOccurrences
  have tags := os.comp PolyRaw.zipIdx
  have clauses : PolyRaw (fun φ : CNF => (List.range φ.length).map
      (fun j => (clauseChoices (occurrences φ) j true, clauseChoices (occurrences φ) j false))) :=
    PolyRaw.listMap PolyRaw.rangeLength
      (pair ((pair (fst.comp os) (pair snd (const true))).comp rawClauseChoices)
        ((pair (fst.comp os) (pair snd (const false))).comp rawClauseChoices))
  have agree : PolyRaw agreement := by
    unfold agreement
    have h₁ : PolyRaw (fun p : (Occurrence × ℕ) × (Occurrence × ℕ) => p.1.1.2.1) :=
      fst.comp (fst.comp (snd.comp fst))
    have h₂ : PolyRaw (fun p : (Occurrence × ℕ) × (Occurrence × ℕ) => p.2.1.2.1) :=
      snd.comp (fst.comp (snd.comp fst))
    exact (PolyRaw.ite (rawEq h₁ h₂)
      (pair (PolyRaw.singleton ((fst.comp snd).comp PolyRaw.succ))
        (PolyRaw.singleton ((snd.comp snd).comp PolyRaw.succ)))
      (const ([0], []))).congr fun p => by simp
  exact PolyRaw.append clauses (PolyRaw.listMap (rawProduct tags tags) (snd.comp agree))

private abbrev GraphInput := List Occurrence × List Condition

private theorem rawBuild : PolyRaw (fun p : GraphInput => build (p.1.length+1) p.2) := by
  let n (p : GraphInput) := p.1.length+1
  let t (p : GraphInput) := p.2.length
  have nP : PolyRaw n := (fst.comp PolyRaw.length).comp PolyRaw.succ
  have tP : PolyRaw t := snd.comp PolyRaw.length
  have bP := rawAdd nP tP
  have dim := rawMul (const 2) bP
  have inputLength (p : GraphInput) : n p + t p ≤ (bitEncode p).length := by
    have h₁ := PolyRaw.length_le_encode_list p.1
    have h₂ := PolyRaw.length_le_encode_list p.2
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    dsimp [n, t]
    omega
  have rng : PolyRaw (fun p : GraphInput => List.range (n p + t p)) :=
    PolyRaw.range bP Polynomial.X (fun p => by simpa using inputLength p)
  have idx : PolyRaw (fun p : GraphInput => List.range (2 * t p)) :=
    PolyRaw.range (rawMul (const 2) tP) (2 * Polynomial.X) (fun p => by
      have := inputLength p
      simp
      omega)
  have terms : PolyRaw (fun p : GraphInput => terminals (n p) p.2) := by
    unfold terminals
    exact PolyRaw.cons (const 0) (PolyRaw.cons (const 1)
      (PolyRaw.listMap idx (rawAdd (rawMul (const 2) (fst.comp nP)) snd)))
  let Row := GraphInput × (ℕ × ℕ)
  have N : PolyRaw (fun p : Row => n p.1) := fst.comp nP
  have X : PolyRaw (fun p : Row => p.2.1) := snd.comp fst
  have Y : PolyRaw (fun p : Row => p.2.2) := snd.comp snd
  have C : PolyRaw (fun p : Row => p.1.2) := fst.comp snd
  have fromRule {i : Row → ℕ} (hi : PolyRaw i) :
      PolyRaw (fun p : Row => p.1.2[(i p)-n p.1]?.getD ([], [])) :=
    (pair C (rawSub hi N)).comp (rawGet ([], []))
  have test : PolyRaw (fun p : Row => linked (n p.1) p.1.2 p.2.1 p.2.2) := by
    unfold linked
    have Xcore := rawLt X N
    have Ycore := rawLt Y N
    have left := rawContains ((fromRule Y).comp fst) X
    have right := rawContains ((fromRule X).comp snd) Y
    exact (PolyRaw.ite Xcore (PolyRaw.ite Ycore (const true) left)
      (PolyRaw.ite Ycore right (rawEq X Y))).congr fun p => by
        by_cases hx : p.2.1 < n p.1 <;> by_cases hy : p.2.2 < n p.1 <;>
          simp [hx, hy, choices, Bool.beq_eq_decide_eq]
  have rawEdge : PolyRaw edge :=
    pair (rawMul (const 2) fst)
      (pair ((rawMul (const 2) snd).comp PolyRaw.succ) (const 1))
  have es : PolyRaw (fun p : GraphInput => edges (n p) p.2) :=
    PolyRaw.listMap (rawFilter (rawProduct rng rng) test) (snd.comp rawEdge)
  exact pair dim (pair es (pair terms (rawAdd (nP.comp PolyRaw.succ) (rawMul (const 2) tP))))

private abbrev MonoInstance := MonotoneThreeSat.MonotoneThreeSatInstance

private def valid (p : MonoInstance) : Bool :=
  p.2.all fun c =>
    decide (c.length = 3) && (c.all fun l => decide (l.1 < p.1)) &&
      (c.all Prod.snd || c.all (fun l => !l.2))

private theorem valid_iff {p : MonoInstance} :
    valid p = true ↔ MonotoneThreeSat.WellFormed p := by
  simp [valid, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private theorem rawValid : PolyRaw valid := by
  unfold valid
  let Row := MonoInstance × CNFClause
  have sz : PolyRaw (fun p : Row => decide (p.2.length = 3)) :=
    rawEq (snd.comp PolyRaw.length) (const 3)
  have bd : PolyRaw (fun p : Row => p.2.all fun l => decide (l.1 < p.1.1)) :=
    rawAll snd (rawLt (snd.comp fst) (fst.comp (fst.comp fst)))
  have pos : PolyRaw (fun p : Row => p.2.all Prod.snd) := rawAll snd (snd.comp snd)
  have neg : PolyRaw (fun p : Row => p.2.all (fun l => !l.2)) := rawAll snd (rawNot (snd.comp snd))
  exact rawAll snd (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) sz bd)
    (PolyRaw.boolOp (· || ·) pos neg))

private def rejected : SteinerTreeInstance := (0, [], [], 0)

private def target (p : MonoInstance) : SteinerTreeInstance :=
  if valid p then instanceOf p.2 else rejected

private theorem rawTarget : PolyRaw target :=
  PolyRaw.ite rawValid (snd.comp ((pair rawOccurrences rawConditions).comp rawBuild)) (const _)

private def translate (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := MonoInstance) x).elim rejected target)

private theorem polyTranslate : Cslib.Complexity.IsPolyTime translate :=
  MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool)))) (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool)))) rawTarget rejected) polyEncode

end PolynomialTime

private theorem mono_sat_iff {p : MonoInstance} (hp : MonotoneThreeSat.WellFormed p) :
    MonotoneThreeSat.MonotoneThreeSatFeasible p ↔ ∃ a, p.2.Satisfies a := by
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨_, ha⟩
  · rintro ⟨a, ha⟩
    let b := List.ofFn (fun j : Fin p.1 => a j.val)
    refine ⟨b, List.length_ofFn, fun c hc => ?_⟩
    obtain ⟨l, hl, hsat⟩ := ha c hc
    have hlt := (hp c hc).2.1 l hl
    refine ⟨l, hl, ?_⟩
    rw [CNFLiteral.satisfies_def, List.getD_eq_getElem _ _ (by simpa [b] using hlt)]
    simpa [b] using hsat

private theorem translate_correct (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = steinerTreeChordalBipartiteDec (translate x) := by
  classical
  have no : steinerTreeChordalBipartiteDec (bitEncode rejected) = false := by
    simp [steinerTreeChordalBipartiteDec, WellFormed, rejected]
  unfold MonotoneThreeSat.monotoneThreeSatDec translate
  cases h : bitDecode (α := MonoInstance) x with
  | none => exact no.symm
  | some p =>
    by_cases hv : valid p = true
    · have hw := valid_iff.mp hv
      have hgood : WellFormed (instanceOf p.2) :=
        built_wellFormed (Nat.succ_pos _) (conditions_separated _)
      apply Bool.eq_iff_iff.mpr
      simpa [target, hv, steinerTreeChordalBipartiteDec, hgood, hw, feasible_iff_sat]
        using mono_sat_iff hw
    · have hn := mt valid_iff.mpr hv
      simp [target, hv, hn, no]

/-- **SAT reduces to STEINER TREE IN CHORDAL BIPARTITE GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Müller and Brandstädt (1987). -/
public theorem satDec_polyManyOneRed_steinerTreeChordalBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeChordalBipartiteDec
    := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
      ⟨translate, polyTranslate, translate_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite
