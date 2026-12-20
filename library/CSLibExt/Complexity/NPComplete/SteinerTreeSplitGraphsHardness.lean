/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# SAT reduces to STEINER TREE IN SPLIT GRAPHS

This module proves `satDec_polyManyOneRed_steinerTreeSplitGraphs` in
`MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs`: SAT (`Cslib.CookLevin.satDec`) has a
polynomial-time many-one reduction to STEINER TREE IN SPLIT GRAPHS (`steinerTreeSplitGraphsDec`).

INSTANCE: a connected split graph `G = (V, E)` (its vertex set partitions into a clique and an
independent set), a terminal set `R ⊆ V`, and a natural number `K`. QUESTION: is there a subtree of
`G` containing every vertex of `R` with at most `K` edges?

This is STEINER TREE IN GRAPHS (`SteinerTreeDefs`) with unit edge weights, restricted to connected
split graphs, where a split graph has a vertex set that partitions into a clique and an independent
set (`IsSplitGraph G`, using Mathlib's `SimpleGraph.IsClique` and `SimpleGraph.IsIndepSet`).
NP-completeness for split graphs is credited to
[K. White, M. Farber and W. Pulleyblank, *Steiner trees, connected domination and strongly chordal
graphs* (pp. 109-124)][white1985steiner] (not read; unverified) and recorded in
[M. Illuri, P. Renjith and N. Sadagopan, *Complexity of Steiner tree in split graphs - dichotomy
results* (abstract)][illuri2016steiner] (not read; unverified).

The instance type and the question are those of `CSLibExt.Complexity.NPComplete.SteinerTreeDefs`
(`SteinerTree.SteinerTreeInstance` and `SteinerTree.SteinerTreeFeasible`). The restriction is added
to `WellFormed`: the parent's well-formedness, every edge weight equal to `1`, and the graph of all
edges (`SteinerTree.Graph i i.2.1`) is a connected split graph. With unit
weights the total weight of an edge set is its number of edges, and a connecting edge set contains
a tree on the terminals with no more edges. The restriction is defined in
`CSLibExt.Complexity.NPComplete.SteinerTreeSplitGraphsMemNP`, which proves membership in
`Cslib.Complexity.NP`.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

The reduction constructed here is derived here by composing the repository's SAT-to-VERTEX-COVER
chain (`Cslib.Complexity.Karp.reduceClique`, `flipKG`, `isToVc`) with a polynomial-time map
`vcToSteiner` that is correct on well-formed vertex-cover encodings `encodeKG k n bits` with
`bits.length = (pairs n).length` and `k ≤ n`, and on the fixed no-instance `noKG`, as produced by
that chain (it is not a reduction on all bitstrings: for example, `vertexCoverDec [] = false`,
whereas `vcToSteiner []` encodes an accepted one-vertex instance):

* Given a graph `H = (V, E)` on `n` vertices and a size bound `k ≤ n`, form a split graph `G` on
  `1 + n + |E|` vertices whose clique is `{0, 1, ..., n}` (a root terminal `0` and one vertex
  `i + 1` per vertex `i` of `H`) and whose independent set has one terminal `n + 1 + t` per edge
  `e_t = {i_t, j_t}` of `H`, joined to `i_t + 1` and `j_t + 1`, with unit edge weights, terminal
  set `{0} ∪ {n + 1, ..., n + |E|}`, and edge budget `|E| + k`.
* Every vertex cover of `H` of size `k` gives a connecting edge set of `k + |E|` edges: one edge
  from `0` to each vertex in the cover and one incident edge per edge of `H`. Conversely, the
  connected component of `0` in any connecting edge set `T` of at most `|E| + k` edges contains all
  `|E| + 1` terminals and at least one endpoint of every edge of `H`, and by
  `SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one` holds at most `k` vertices from
  `{1, ..., n}`, which pads to a `k`-vertex cover when `k ≤ n`.
* The bit-string emitter uses finite-state scans (`StreamScan.polyScan`), frame utilities
  (`FrameLoop`), polynomial padding (`PHCollapse.polySize`), binary increment
  (`ClosestBinarySucc.incBits`), and bounded iteration (`IsPolyTime.iterate`).

## References

* [K. White, M. Farber and W. Pulleyblank, *Steiner trees, connected domination and strongly chordal
  graphs* (pp. 109-124)][white1985steiner] (not read; unverified).
* [M. Illuri, P. Renjith and N. Sadagopan, *Complexity of Steiner tree in split graphs - dichotomy
  results* (abstract)][illuri2016steiner] (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open Cslib.Complexity.Karp

/-! ### Pure split-graph construction from a vertex-cover instance -/

private def cliqueEdges (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun b0 =>
    (List.range (b0 + 1)).map fun a => (a, b0 + 1, 1)

private def incEdgesAux : ℕ → List ((ℕ × ℕ) × Bool) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | w, ((i, j), true) :: ps => (i + 1, w, 1) :: (j + 1, w, 1) :: incEdgesAux (w + 1) ps
  | w, (_, false) :: ps => incEdgesAux w ps

private def incEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ × ℕ) :=
  incEdgesAux (n + 1) ((pairs n).zip bits)

private def termList (n m : ℕ) : List ℕ :=
  0 :: List.range' (n + 1) m

private def activePairs (ps : List ((ℕ × ℕ) × Bool)) : List (ℕ × ℕ) :=
  (ps.filter (·.2)).map Prod.fst

private def incEdgesFrom : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | w, (i, j) :: es => (i + 1, w, 1) :: (j + 1, w, 1) :: incEdgesFrom (w + 1) es

private def vcInst (k n : ℕ) (bits : List Bool) : SteinerTreeInstance :=
  let m := (bits.filter id).length
  (1 + n + m, cliqueEdges n ++ incEdges n bits, termList n m, m + k)

private theorem incEdgesAux_eq (w : ℕ) (ps : List ((ℕ × ℕ) × Bool)) :
    incEdgesAux w ps = incEdgesFrom w (activePairs ps) := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨⟨i, j⟩, b⟩
    cases b <;> simp [incEdgesAux, activePairs, incEdgesFrom, ih]

private theorem activePairs_length (n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) :
    (activePairs ((pairs n).zip bits)).length = (bits.filter id).length := by
  have haux : ∀ (ps : List (ℕ × ℕ)) (bs : List Bool), bs.length = ps.length →
      (activePairs (ps.zip bs)).length = (bs.filter id).length := by
    intro ps
    induction ps with
    | nil =>
      intro bs hbs
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
      rfl
    | cons p ps ih =>
      intro bs hbs
      rcases bs with _ | ⟨b, bs⟩
      · simp at hbs
      · have ih' := ih bs (by simpa using hbs)
        cases b
        · simpa [activePairs] using ih'
        · simpa [activePairs] using congrArg Nat.succ ih'
  exact haux (pairs n) bits hlen

private theorem mem_activePairs_zip {n i j : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hij : i < j) (hj : j < n) :
    (i, j) ∈ activePairs ((pairs n).zip bits) ↔ adjBits n bits i j = true := by
  rw [activePairs, List.mem_map]
  constructor
  · rintro ⟨⟨p, b⟩, hpb, rfl⟩
    simp only [List.mem_filter] at hpb
    obtain ⟨hzip, hb⟩ := hpb
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨idx, hidx, hget⟩ := hzip
    have hidxp : idx < (pairs n).length := by simp at hidx; omega
    have hidxb : idx < bits.length := by omega
    rw [List.getElem_zip] at hget
    have hp : (pairs n)[idx] = (i, j) := congrArg Prod.fst hget
    have hbv : bits[idx] = b := congrArg Prod.snd hget
    have hmem : (i, j) ∈ pairs n := mem_pairs.2 ⟨hij, hj⟩
    have hpos : (pairs n).idxOf (i, j) = idx := by
      have hidxlt : (pairs n).idxOf (i, j) < (pairs n).length := List.idxOf_lt_length_of_mem hmem
      exact (List.Nodup.getElem_inj_iff (pairs_nodup n)).mp (by rw [List.getElem_idxOf hidxlt, hp])
    rw [adjBits_eq_getElem hlen hij hj]
    simpa [hpos, hbv] using hb
  · intro hadj
    rw [adjBits_eq_getElem hlen hij hj] at hadj
    have hmem : (i, j) ∈ pairs n := mem_pairs.2 ⟨hij, hj⟩
    let idx := (pairs n).idxOf (i, j)
    have hidxp : idx < (pairs n).length := List.idxOf_lt_length_of_mem hmem
    have hidxb : idx < bits.length := by omega
    refine ⟨((i, j), true), List.mem_filter.2 ⟨?_, rfl⟩, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [hidxp, hidxb], ?_⟩
    rw [List.getElem_zip]
    exact Prod.ext (List.getElem_idxOf hidxp) hadj

private theorem activePairs_lt {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (he : e ∈ activePairs ((pairs n).zip bits)) : e.1 < e.2 ∧ e.2 < n := by
  rw [activePairs, List.mem_map] at he
  obtain ⟨⟨p, b⟩, hpb, rfl⟩ := he
  exact mem_pairs.1 (List.of_mem_zip (List.mem_filter.1 hpb).1).1

private theorem mem_cliqueEdges {n : ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ cliqueEdges n ↔ e.1 < e.2.1 ∧ e.2.1 ≤ n ∧ e.2.2 = 1 := by
  rcases e with ⟨a, b, w⟩
  simp only [cliqueEdges, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b0, hb0, a0, ha0, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hab, hbn, rfl⟩
    exact ⟨b - 1, by omega, a, by omega, rfl, by omega, rfl⟩

private theorem cliqueEdges_nodup (n : ℕ) : (cliqueEdges n).Nodup := by
  rw [cliqueEdges, List.nodup_flatMap]
  refine ⟨fun b0 _ => List.Nodup.map (fun a₁ a₂ h => by simpa using h) List.nodup_range, ?_⟩
  refine List.nodup_range.imp fun {b₁ b₂} hne e h₁ h₂ => hne ?_
  simp only [List.mem_map] at h₁ h₂
  obtain ⟨a₁, -, rfl⟩ := h₁
  obtain ⟨a₂, -, h⟩ := h₂
  simp only [Prod.mk.injEq] at h
  omega

private theorem incEdgesFrom_mem {w : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (h : e ∈ incEdgesFrom w es) :
    ∃ t : Fin es.length, (e.1 = es[t.1].1 + 1 ∨ e.1 = es[t.1].2 + 1) ∧ e.2.1 = w + t.1 ∧
      e.2.2 = 1 := by
  induction es generalizing w with
  | nil => simp [incEdgesFrom] at h
  | cons p es ih =>
    rcases p with ⟨i, j⟩
    simp only [incEdgesFrom, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨⟨0, by simp⟩, Or.inl rfl, rfl, rfl⟩
    · exact ⟨⟨0, by simp⟩, Or.inr rfl, rfl, rfl⟩
    · obtain ⟨t, ht1, ht2, ht3⟩ := ih h
      exact ⟨⟨t.1 + 1, by simp⟩, ht1,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht2, ht3⟩

private theorem incEdgesFrom_mem_left {w : ℕ} {es : List (ℕ × ℕ)} (t : Fin es.length) :
    (es[t.1].1 + 1, w + t.1, 1) ∈ incEdgesFrom w es := by
  induction es generalizing w with
  | nil => exact Fin.elim0 t
  | cons p es ih =>
    rcases p with ⟨i, j⟩
    cases t using Fin.cases with
    | zero => simp [incEdgesFrom]
    | succ t =>
      simp only [incEdgesFrom, List.mem_cons]
      right; right
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (w := w + 1) t

private theorem incEdgesFrom_mem_right {w : ℕ} {es : List (ℕ × ℕ)} (t : Fin es.length) :
    (es[t.1].2 + 1, w + t.1, 1) ∈ incEdgesFrom w es := by
  induction es generalizing w with
  | nil => exact Fin.elim0 t
  | cons p es ih =>
    rcases p with ⟨i, j⟩
    cases t using Fin.cases with
    | zero => simp [incEdgesFrom]
    | succ t =>
      simp only [incEdgesFrom, List.mem_cons]
      right; right
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (w := w + 1) t

private theorem incEdgesFrom_nodup {w : ℕ} {es : List (ℕ × ℕ)} (hlt : ∀ e ∈ es, e.1 < e.2) :
    (incEdgesFrom w es).Nodup := by
  induction es generalizing w with
  | nil => simp [incEdgesFrom]
  | cons p es ih =>
    rcases p with ⟨i, j⟩
    have hij : i < j := hlt (i, j) (by simp)
    have htail := ih (w := w + 1) (fun e he => hlt e (List.mem_cons_of_mem _ he))
    simp only [incEdgesFrom, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨by intro h; simp only [Prod.mk.injEq] at h; omega, fun hm => ?_⟩,
      fun hm => ?_, htail⟩
    · obtain ⟨t, -, ht, -⟩ := incEdgesFrom_mem hm
      dsimp only at ht
      omega
    · obtain ⟨t, -, ht, -⟩ := incEdgesFrom_mem hm
      dsimp only at ht
      omega

private theorem vcInst_edge_props {k n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) {e : ℕ × ℕ × ℕ}
    (he : e ∈ (vcInst k n bits).2.1) :
    e.1 < e.2.1 ∧ e.2.1 < (vcInst k n bits).1 ∧ e.1 ≤ n ∧ e.2.2 = 1 := by
  simp only [vcInst, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨h1, h2, h3⟩ := mem_cliqueEdges.1 he
    exact ⟨h1, by simp [vcInst]; omega, by omega, h3⟩
  · rw [incEdges, incEdgesAux_eq] at he
    obtain ⟨t, ht1, ht2, ht3⟩ := incEdgesFrom_mem he
    have hlt := activePairs_lt (List.getElem_mem t.2)
    have hlenA := activePairs_length n bits hlen
    have htlt : t.1 < (bits.filter id).length := by omega
    refine ⟨?_, ?_, ?_, ht3⟩
    · rcases ht1 with h | h <;> omega
    · simp only [vcInst]; omega
    · rcases ht1 with h | h <;> omega

private theorem vcInst_wellFormed {k n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) :
    WellFormed (vcInst k n bits) := by
  set i := vcInst k n bits
  set es := activePairs ((pairs n).zip bits)
  have hlenA : es.length = (bits.filter id).length := activePairs_length n bits hlen
  have hndE : i.2.1.Nodup := by
    simp only [i, vcInst, List.nodup_append, incEdges, incEdgesAux_eq]
    refine ⟨cliqueEdges_nodup n, incEdgesFrom_nodup (fun e he => (activePairs_lt he).1), ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (mem_cliqueEdges.1 ha).2.1
    obtain ⟨t, -, ht, -⟩ := incEdgesFrom_mem hb
    omega
  have hndR : i.2.2.1.Nodup := by
    simp only [i, vcInst, termList, List.nodup_cons, List.mem_range']
    refine ⟨by rintro ⟨t, -, ht⟩; omega, List.nodup_range'⟩
  have hRlt : ∀ t ∈ i.2.2.1, t < i.1 := by
    intro t ht
    change t < 1 + n + (bits.filter id).length
    simp only [i, vcInst, termList, List.mem_cons, List.mem_range'] at ht
    rcases ht with rfl | ⟨j, hj, rfl⟩ <;> omega
  have hSWF : SteinerTree.WellFormed i := by
    refine ⟨hndE, fun e he => ?_, fun e1 he1 e2 he2 h => ?_, hndR, hRlt⟩
    · obtain ⟨h1, h2, -, h4⟩ := vcInst_edge_props hlen he
      exact ⟨h1.trans h2, h2, by omega, by omega⟩
    · obtain ⟨h1a, -, -, h1w⟩ := vcInst_edge_props hlen he1
      obtain ⟨h2a, -, -, h2w⟩ := vcInst_edge_props hlen he2
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha (Prod.ext hb (h1w.trans h2w.symm))
      · omega
  have hw1 : ∀ e ∈ i.2.1, e.2.2 = 1 := fun e he => (vcInst_edge_props hlen he).2.2.2
  have h0lt : 0 < i.1 := by simp [i, vcInst]
  have hzero_adj : ∀ v : Fin i.1, v.1 ≠ 0 → v.1 ≤ n →
      (SteinerTree.Graph i i.2.1).Adj ⟨0, h0lt⟩ v := by
    intro v hv0 hvn
    have hvpos : 0 < v.1 := Nat.pos_of_ne_zero hv0
    refine ⟨fun h => hv0 (congrArg Fin.val h).symm, Or.inl ?_⟩
    dsimp only
    rw [List.mem_map]
    exact ⟨(0, v.1, 1), List.mem_append.2 (Or.inl (mem_cliqueEdges.2 ⟨hvpos, hvn, rfl⟩)), rfl⟩
  have hconn : (SteinerTree.Graph i i.2.1).Connected := by
    let : Nonempty (Fin i.1) := ⟨⟨0, h0lt⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach0 : ∀ x : Fin i.1,
        (SteinerTree.Graph i i.2.1).Reachable ⟨0, h0lt⟩ x := by
      intro x
      by_cases hx0 : x.1 = 0
      · have : x = ⟨0, h0lt⟩ := Fin.ext hx0
        rw [this]
      · by_cases hxn : x.1 ≤ n
        · exact (hzero_adj x hx0 hxn).reachable
        · have hxlt : x.1 < 1 + n + (bits.filter id).length := x.2
          let t : Fin es.length := ⟨x.1 - (n + 1), by omega⟩
          have hlt := activePairs_lt (List.getElem_mem t.2)
          let u0 : Fin i.1 := ⟨es[t.1].1 + 1, by simp [i, vcInst]; omega⟩
          have hadj1 : (SteinerTree.Graph i i.2.1).Adj ⟨0, h0lt⟩ u0 :=
            hzero_adj u0 (by simp [u0]) (by simp [u0]; omega)
          have hadj2 : (SteinerTree.Graph i i.2.1).Adj u0 x := by
            refine ⟨fun h => by have := congrArg Fin.val h; simp [u0] at this; omega, Or.inl ?_⟩
            dsimp only
            rw [List.mem_map]
            have hmem : (es[t.1].1 + 1, n + 1 + t.1, 1) ∈ incEdges n bits := by
              rw [incEdges, incEdgesAux_eq]
              exact incEdgesFrom_mem_left t
            have hxt : n + 1 + t.1 = x.1 := by simp [t]; omega
            rw [hxt] at hmem
            exact ⟨(es[t.1].1 + 1, x.1, 1), List.mem_append.2 (Or.inr hmem), rfl⟩
          exact hadj1.reachable.trans hadj2.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  have hsplit : IsSplitGraph (SteinerTree.Graph i i.2.1) := by
    refine ⟨{v : Fin i.1 | v.1 ≤ n}, ?_, ?_⟩
    · intro a ha b hb hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · refine ⟨hab, Or.inl ?_⟩
        dsimp only
        rw [List.mem_map]
        exact ⟨(a.1, b.1, 1), List.mem_append.2 (Or.inl (mem_cliqueEdges.2 ⟨hlt, hb, rfl⟩)), rfl⟩
      · refine ⟨hab, Or.inr ?_⟩
        dsimp only
        rw [List.mem_map]
        exact ⟨(b.1, a.1, 1), List.mem_append.2 (Or.inl (mem_cliqueEdges.2 ⟨hgt, ha, rfl⟩)), rfl⟩
    · intro a ha b hb _ hadj
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ha hb
      rcases hadj.2 with h | h <;>
      · rw [List.mem_map] at h
        obtain ⟨e, he, heq⟩ := h
        have hle := (vcInst_edge_props hlen he).2.2.1
        have := congrArg Prod.fst heq
        dsimp only at this
        omega
  exact ⟨hSWF, hw1, hconn, hsplit⟩

/-! ### Combinatorial equivalence with vertex cover -/

private theorem card_edgeSet_graph_le (i : SteinerTreeInstance) (T : List (ℕ × ℕ × ℕ)) :
    Nat.card (SteinerTree.Graph i T).edgeSet ≤ T.length := by
  classical
  let f : (ℕ × ℕ × ℕ) → Option (Sym2 (Fin i.1)) := fun e =>
    if h : e.1 < i.1 ∧ e.2.1 < i.1 then some s(⟨e.1, h.1⟩, ⟨e.2.1, h.2⟩) else none
  let S : Finset (Sym2 (Fin i.1)) := (T.filterMap f).toFinset
  have hsub : (SteinerTree.Graph i T).edgeFinset ⊆ S := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he.2 with h | h
      · rw [List.mem_map] at h
        obtain ⟨t, ht, hteq⟩ := h
        simp only [Prod.mk.injEq] at hteq
        rw [List.mem_toFinset, List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [f]
        rw [dite_eq_left ⟨by omega, by omega⟩]
        congr 1
        exact congrArg₂ (fun a b => s(a, b)) (Fin.ext hteq.1) (Fin.ext hteq.2)
      · rw [List.mem_map] at h
        obtain ⟨t, ht, hteq⟩ := h
        simp only [Prod.mk.injEq] at hteq
        rw [List.mem_toFinset, List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [f]
        rw [dite_eq_left ⟨by omega, by omega⟩]
        congr 1
        exact Sym2.eq_swap.trans
          (congrArg₂ (fun a b => s(a, b)) (Fin.ext hteq.2) (Fin.ext hteq.1))
  have hcard : Nat.card (SteinerTree.Graph i T).edgeSet =
      (SteinerTree.Graph i T).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [hcard]
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _))

private theorem card_supp_component_le (i : SteinerTreeInstance) (T : List (ℕ × ℕ × ℕ))
    (r : Fin i.1) :
    Nat.card ((SteinerTree.Graph i T).connectedComponentMk r).supp ≤ T.length + 1 := by
  classical
  set c := (SteinerTree.Graph i T).connectedComponentMk r
  have h1 : Nat.card c.supp ≤ Nat.card c.toSimpleGraph.edgeSet + 1 :=
    c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hinj : Function.Injective (Sym2.map (Subtype.val : c.supp → Fin i.1)) :=
    Sym2.map.injective Subtype.val_injective
  have hmaps : Set.MapsTo (Sym2.map (Subtype.val : c.supp → Fin i.1))
      c.toSimpleGraph.edgeSet (SteinerTree.Graph i T).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact he
  have h2 : Nat.card c.toSimpleGraph.edgeSet ≤ Nat.card (SteinerTree.Graph i T).edgeSet := by
    have hfin := Finite.of_fintype (SteinerTree.Graph i T).edgeSet
    exact Nat.card_le_card_of_injective (hmaps.restrict _ _ _)
      (fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)))
  exact h1.trans (Nat.add_le_add_right (h2.trans (card_edgeSet_graph_le i T)) 1)

private noncomputable def pickInc {n : ℕ} (s : Finset (Fin n)) :
    ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | w, (u, v) :: rest =>
    (by
      classical
      exact if h : u < n then if (⟨u, h⟩ : Fin n) ∈ s then (u + 1, w, 1) else (v + 1, w, 1)
        else (v + 1, w, 1)) :: pickInc s (w + 1) rest

private theorem pickInc_sublist {n : ℕ} (s : Finset (Fin n)) (w : ℕ) (l : List (ℕ × ℕ)) :
    (pickInc s w l).Sublist (incEdgesFrom w l) := by
  induction l generalizing w with
  | nil => simp [pickInc, incEdgesFrom]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [pickInc, incEdgesFrom]
    split_ifs
    · exact List.Sublist.cons_cons _ (List.Sublist.cons _ (ih (w + 1)))
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (ih (w + 1)))
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (ih (w + 1)))

private theorem pickInc_length {n : ℕ} (s : Finset (Fin n)) (w : ℕ) (l : List (ℕ × ℕ)) :
    (pickInc s w l).length = l.length := by
  induction l generalizing w with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp [pickInc, ih]

private theorem pickInc_mem_at {n : ℕ} (s : Finset (Fin n)) (w : ℕ) (l : List (ℕ × ℕ))
    (t : Fin l.length) (hu : l[t.1].1 < n) :
    (if (⟨l[t.1].1, hu⟩ : Fin n) ∈ s then (l[t.1].1 + 1, w + t.1, 1)
      else (l[t.1].2 + 1, w + t.1, 1)) ∈ pickInc s w l := by
  induction l generalizing w with
  | nil => exact Fin.elim0 t
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    cases t using Fin.cases with
    | zero =>
      simp only [pickInc, Fin.val_zero, List.getElem_cons_zero, Nat.add_zero, List.mem_cons]
      left
      have hu' : u < n := by simpa using hu
      by_cases hm : (⟨u, hu'⟩ : Fin n) ∈ s
      · simp [dite_eq_left hu', hm]
      · simp [dite_eq_left hu', hm]
    | succ t =>
      simp only [pickInc, Fin.val_succ, List.getElem_cons_succ, List.mem_cons]
      right
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (w + 1) t hu

private theorem vcInst_feasible_iff {k n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hkn : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      SteinerTreeFeasible (vcInst k n bits) := by
  classical
  set i := vcInst k n bits
  set es := activePairs ((pairs n).zip bits)
  have hlenA : es.length = (bits.filter id).length := activePairs_length n bits hlen
  have h0lt : 0 < i.1 := by simp [i, vcInst]
  constructor
  · rintro ⟨s, hcard, hcov⟩
    let T₁ : List (ℕ × ℕ × ℕ) :=
      (cliqueEdges n).filter fun e => e.1 = 0 ∧ ∃ h : e.2.1 - 1 < n, ⟨e.2.1 - 1, h⟩ ∈ s
    let T₂ := pickInc s (n + 1) es
    let T := T₁ ++ T₂
    have hTsub : T.Sublist i.2.1 := by
      simp only [T, i, vcInst, incEdges, incEdgesAux_eq]
      exact List.filter_sublist.append (pickInc_sublist s (n + 1) es)
    have hT₁_len : T₁.length = s.card := by
      have hnd : T₁.Nodup := (cliqueEdges_nodup n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      let g : Fin n → ℕ × ℕ × ℕ := fun v => (0, v.1 + 1, 1)
      have hinj : Function.Injective g := fun a b h => Fin.ext (by simp [g] at h; omega)
      have heq : T₁.toFinset = s.image g := by
        ext e
        simp only [T₁, List.mem_toFinset, List.mem_filter, mem_cliqueEdges, Finset.mem_image,
          decide_eq_true_eq]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h0, hlt, hmem⟩
          rcases e with ⟨a, b, w⟩
          dsimp only at h1 h2 h3 h0 hlt hmem
          refine ⟨⟨b - 1, hlt⟩, hmem, ?_⟩
          dsimp only [g]
          exact Prod.ext h0.symm (Prod.ext (by dsimp only; omega) h3.symm)
        · rintro ⟨v, hv, rfl⟩
          simp only [g, Nat.add_sub_cancel]
          exact ⟨⟨by omega, by omega, trivial⟩, trivial, v.2, hv⟩
      rw [heq, Finset.card_image_of_injective _ hinj]
    have hT_wt : (T.map fun e => e.2.2).sum ≤ i.2.2.2 := by
      have hsum : (T.map fun e => e.2.2).sum = T.length := by
        rw [List.map_congr_left (g := fun _ => 1)
          (fun e he => (vcInst_edge_props hlen (hTsub.subset he)).2.2.2),
          List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
      rw [hsum]
      simp only [T, List.length_append, hT₁_len, T₂, pickInc_length, hcard, hlenA, i, vcInst]
      omega
    have hRlt : ∀ t ∈ i.2.2.1, t < i.1 := (vcInst_wellFormed hlen).1.2.2.2.2
    have h0_to_s : ∀ v : Fin n, v ∈ s →
        (SteinerTree.Graph i T).Adj ⟨0, h0lt⟩ ⟨v.1 + 1, by simp [i, vcInst]; omega⟩ := by
      intro v hv
      refine ⟨fun h => by have := congrArg Fin.val h; simp at this, Or.inl ?_⟩
      dsimp only
      rw [List.mem_map]
      refine ⟨(0, v.1 + 1, 1), List.mem_append.2 (Or.inl ?_), rfl⟩
      simp only [T₁, List.mem_filter, mem_cliqueEdges, decide_eq_true_eq, Nat.add_sub_cancel]
      exact ⟨⟨by omega, by omega, trivial⟩, trivial, v.2, hv⟩
    have hreach0 : ∀ a ∈ i.2.2.1, ∀ ha : a < i.1,
        (SteinerTree.Graph i T).Reachable ⟨0, h0lt⟩ ⟨a, ha⟩ := by
      intro a ha hal
      simp only [i, vcInst, termList, List.mem_cons, List.mem_range'] at ha
      rcases ha with rfl | ⟨t0, ht0, rfl⟩
      · rfl
      · let t : Fin es.length := ⟨t0, by omega⟩
        have hlt := activePairs_lt (List.getElem_mem t.2)
        have hu_lt : es[t.1].1 < n := by omega
        have hv_lt : es[t.1].2 < n := hlt.2
        have hadjH : (toGraph n bits).Adj ⟨es[t.1].1, hu_lt⟩ ⟨es[t.1].2, hv_lt⟩ := by
          refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
          exact (mem_activePairs_zip hlen hlt.1 hv_lt).1 (List.getElem_mem t.2)
        have hmem_pick := pickInc_mem_at s (n + 1) es t hu_lt
        have ht_eq : n + 1 + t.1 = n + 1 + 1 * t0 := by simp [t]
        by_cases hu : (⟨es[t.1].1, hu_lt⟩ : Fin n) ∈ s
        · rw [ite_eq_left hu, ht_eq] at hmem_pick
          have hadj2 : (SteinerTree.Graph i T).Adj
              ⟨es[t.1].1 + 1, by simp [i, vcInst]; omega⟩ ⟨n + 1 + 1 * t0, hal⟩ := by
            refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Or.inl ?_⟩
            dsimp only
            rw [List.mem_map]
            exact ⟨(es[t.1].1 + 1, n + 1 + 1 * t0, 1), List.mem_append.2 (Or.inr hmem_pick), rfl⟩
          exact (h0_to_s ⟨es[t.1].1, hu_lt⟩ hu).reachable.trans hadj2.reachable
        · have hv : (⟨es[t.1].2, hv_lt⟩ : Fin n) ∈ s := by
            rcases hcov hadjH with h1 | h2
            · exact absurd h1 hu
            · exact h2
          rw [ite_eq_right hu, ht_eq] at hmem_pick
          have hadj2 : (SteinerTree.Graph i T).Adj
              ⟨es[t.1].2 + 1, by simp [i, vcInst]; omega⟩ ⟨n + 1 + 1 * t0, hal⟩ := by
            refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Or.inl ?_⟩
            dsimp only
            rw [List.mem_map]
            exact ⟨(es[t.1].2 + 1, n + 1 + 1 * t0, 1), List.mem_append.2 (Or.inr hmem_pick), rfl⟩
          exact (h0_to_s ⟨es[t.1].2, hv_lt⟩ hv).reachable.trans hadj2.reachable
    exact ⟨T, hTsub, hT_wt, hRlt, fun a ha hal b hb hbl =>
      (hreach0 a ha hal).symm.trans (hreach0 b hb hbl)⟩
  · rintro ⟨T, hTsub, hTwt, -, hreach⟩
    have hTlen : T.length ≤ (bits.filter id).length + k := by
      have hsum : (T.map fun e => e.2.2).sum = T.length := by
        rw [List.map_congr_left (g := fun _ => 1)
          (fun e he => (vcInst_edge_props hlen (hTsub.subset he)).2.2.2),
          List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
      rw [← hsum]
      exact hTwt
    set c := (SteinerTree.Graph i T).connectedComponentMk ⟨0, h0lt⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v =>
      (⟨v.1 + 1, by simp [i, vcInst]; omega⟩ : Fin i.1) ∈ c.supp
    have hScov : (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
      intro u v huv
      have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv.1
      have hadj : adjBits n bits (min u.1 v.1) (max u.1 v.1) = true := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact huv.2
        · rw [min_eq_right hgt.le, max_eq_left hgt.le, adjBits_comm]; exact huv.2
      have hmem : (min u.1 v.1, max u.1 v.1) ∈ es :=
        (mem_activePairs_zip hlen (by omega) (by omega)).2 hadj
      obtain ⟨t0, ht0, hget⟩ := List.mem_iff_getElem.1 hmem
      have hterm_mem : n + 1 + t0 ∈ i.2.2.1 := by
        simp only [i, vcInst, termList, List.mem_cons, List.mem_range']
        exact Or.inr ⟨t0, by omega, by omega⟩
      have h0_mem : 0 ∈ i.2.2.1 := by simp [i, vcInst, termList]
      have hterm_lt : n + 1 + t0 < i.1 := by simp [i, vcInst]; omega
      have hr : (SteinerTree.Graph i T).Reachable ⟨0, h0lt⟩ ⟨n + 1 + t0, hterm_lt⟩ :=
        hreach 0 h0_mem h0lt (n + 1 + t0) hterm_mem hterm_lt
      have hwalk_step : ∀ {a b : Fin i.1}, (SteinerTree.Graph i T).Walk a b → a ≠ b →
          ∃ prev, (SteinerTree.Graph i T).Adj prev a ∧
            (SteinerTree.Graph i T).Reachable b prev := by
        intro a b p hab
        cases p with
        | nil => exact absurd rfl hab
        | cons h p' => exact ⟨_, h.symm, p'.reachable.symm⟩
      obtain ⟨p⟩ := hr.symm
      obtain ⟨prev, hadj_prev, hprev_reach⟩ :=
        hwalk_step p (fun h => by have := congrArg Fin.val h; simp at this)
      have hprev_c : prev ∈ c.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c prev).2
          (SimpleGraph.ConnectedComponent.eq.2 hprev_reach.symm)
      have hprev_edge : (prev.1, n + 1 + t0, 1) ∈ incEdges n bits := by
        rcases hadj_prev.2 with h | h
        · rw [List.mem_map] at h
          obtain ⟨e, heT, heq⟩ := h
          have heE := hTsub.subset heT
          have hw := (vcInst_edge_props hlen heE).2.2.2
          have he_eq : e = (prev.1, n + 1 + t0, 1) := by
            rcases e with ⟨a, b, w⟩
            simp only [Prod.mk.injEq] at heq
            dsimp only at hw
            exact Prod.ext heq.1 (Prod.ext heq.2 hw)
          subst he_eq
          simp only [i, vcInst, List.mem_append] at heE
          rcases heE with hcl | hinc
          · have hcl' := (mem_cliqueEdges.1 hcl).2.1
            dsimp only at hcl'
            omega
          · exact hinc
        · rw [List.mem_map] at h
          obtain ⟨e, heT, heq⟩ := h
          have heE := hTsub.subset heT
          have hle := (vcInst_edge_props hlen heE).2.2.1
          have hfst := congrArg Prod.fst heq
          dsimp only at hfst
          omega
      rw [incEdges, incEdgesAux_eq] at hprev_edge
      obtain ⟨t', ht'1, ht'2, -⟩ := incEdgesFrom_mem hprev_edge
      have ht'eq : t'.1 = t0 := by dsimp only at ht'2; omega
      have hes_eq : es[t'.1] = (min u.1 v.1, max u.1 v.1) := by
        simpa [ht'eq] using hget
      rw [hes_eq] at ht'1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht'1
        rcases ht'1 with h1 | h2
        · left
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨u.1 + 1, by simp [i, vcInst]; omega⟩ : Fin i.1) = prev := Fin.ext h1.symm
          rwa [this]
        · right
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨v.1 + 1, by simp [i, vcInst]; omega⟩ : Fin i.1) = prev := Fin.ext h2.symm
          rwa [this]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at ht'1
        rcases ht'1 with h1 | h2
        · right
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨v.1 + 1, by simp [i, vcInst]; omega⟩ : Fin i.1) = prev := Fin.ext h1.symm
          rwa [this]
        · left
          simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have : (⟨u.1 + 1, by simp [i, vcInst]; omega⟩ : Fin i.1) = prev := Fin.ext h2.symm
          rwa [this]
    have hScard_le : S.card ≤ k := by
      let A : Finset (Fin i.1) := {⟨0, h0lt⟩}
      let B : Finset (Fin i.1) := S.image fun v => ⟨v.1 + 1, by simp [i, vcInst]; omega⟩
      let C : Finset (Fin i.1) := (Finset.univ : Finset (Fin (bits.filter id).length)).image
        fun t => ⟨n + 1 + t.1, by simp [i, vcInst]; omega⟩
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, Finset.mem_singleton] at hxA
        simp only [B, Finset.mem_image] at hxB
        obtain ⟨v, -, hv⟩ := hxB
        have := congrArg Fin.val (hxA.symm.trans hv.symm)
        simp at this
      have hAC : Disjoint A C := by
        rw [Finset.disjoint_left]
        intro x hxA hxC
        simp only [A, Finset.mem_singleton] at hxA
        simp only [C, Finset.mem_image] at hxC
        obtain ⟨t, -, ht⟩ := hxC
        have := congrArg Fin.val (hxA.symm.trans ht.symm)
        simp at this
        omega
      have hBC : Disjoint B C := by
        rw [Finset.disjoint_left]
        intro x hxB hxC
        simp only [B, Finset.mem_image] at hxB
        simp only [C, Finset.mem_image] at hxC
        obtain ⟨v, -, rfl⟩ := hxB
        obtain ⟨t, -, ht⟩ := hxC
        have := congrArg Fin.val ht
        simp at this
        omega
      have hsub : A ∪ B ∪ C ⊆ c.supp.toFinset := by
        intro x hx
        rw [Set.mem_toFinset]
        simp only [Finset.mem_union] at hx
        rcases hx with (hxA | hxB) | hxC
        · simp only [A, Finset.mem_singleton] at hxA
          subst hxA
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨0, h0lt⟩).2 rfl
        · simp only [B, Finset.mem_image] at hxB
          obtain ⟨v, hv, rfl⟩ := hxB
          exact (Finset.mem_filter.1 hv).2
        · simp only [C, Finset.mem_image] at hxC
          obtain ⟨t, -, rfl⟩ := hxC
          have h0_mem : 0 ∈ i.2.2.1 := by simp [i, vcInst, termList]
          have ht_mem : n + 1 + t.1 ∈ i.2.2.1 := by
            simp only [i, vcInst, termList, List.mem_cons, List.mem_range']
            exact Or.inr ⟨t.1, t.2, by omega⟩
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff c _).2
            (SimpleGraph.ConnectedComponent.eq.2
              (hreach 0 h0_mem h0lt (n + 1 + t.1) ht_mem (by simp [i, vcInst]; omega)).symm)
      have hcardA : A.card = 1 := Finset.card_singleton _
      have hcardB : B.card = S.card :=
        Finset.card_image_of_injective _
          (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      have hcardC : C.card = (bits.filter id).length := by
        rw [Finset.card_image_of_injective _
          (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      have hcardU : (A ∪ B ∪ C).card = 1 + S.card + (bits.filter id).length := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩),
          Finset.card_union_of_disjoint hAB, hcardA, hcardB, hcardC]
      have hcsupp : c.supp.toFinset.card = Nat.card c.supp := by
        rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      have hbound : Nat.card c.supp ≤ T.length + 1 := card_supp_component_le i T ⟨0, h0lt⟩
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨S', hSsub, hS'card⟩ := Finset.exists_subset_card_eq
      (show k - S.card ≤ Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨S ∪ S', ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_right hSsub disjoint_compl_right), hS'card]
      omega
    · intro u v huv
      rcases hScov huv with hu | hv
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_union_left _ hu))
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ hv))

/-! ### Multi-frame helpers and unary-to-binary conversion -/

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.DenseSAT.Converter (delimit_eq bitEncode_eq_flatMap)
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private def afterN : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => afterN k (afterFrame s)

private def frameN (k : ℕ) (s : List Bool) : List Bool :=
  firstFrame (afterN k s)

private theorem polyAfterN : ∀ k : ℕ, IsPolyTime (afterN k)
  | 0 => ⟨Turing.idComputableInPolyTime _⟩
  | k + 1 => polyAfterFrame.comp (polyAfterN k)

private theorem polyFrameN (k : ℕ) : IsPolyTime (frameN k) :=
  (polyAfterN k).comp polyFirstFrame

private theorem afterN_succ (k : ℕ) (s : List Bool) :
    afterN (k + 1) s = afterFrame (afterN k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (afterFrame s)

private theorem length_frameN_afterN (k : ℕ) (s : List Bool) :
    2 * (frameN k s).length + (afterN (k + 1) s).length ≤ (afterN k s).length := by
  rw [afterN_succ]
  exact length_frames (afterN k s)

private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private theorem scan_incStep (l : List Bool) : scan incStep incFinish true l = incBits l := by
  have hf (x : List Bool) : scan incStep incFinish false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, incStep, ih]
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [scan, incStep, incBits, ih, hf]

private theorem polyIncBits : IsPolyTime incBits := by
  have h := polyScan incStep incFinish true
  rwa [show scan incStep incFinish true = incBits from funext scan_incStep] at h

private theorem length_incBits (l : List Bool) : (incBits l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [incBits]
  | cons b l ih =>
    cases b
    · simp [incBits]
    · simp [incBits]; omega

private def unaryStep (s : List Bool) : List Bool :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ incBits (afterFrame s)

private theorem polyUnaryStep : IsPolyTime unaryStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyIncBits))

private theorem length_unaryStep (s : List Bool) : (unaryStep s).length ≤ s.length + 1 := by
  unfold unaryStep
  split_ifs with h
  · omega
  · have hf := length_frames s
    have hi := length_incBits (afterFrame s)
    have hpos : 0 < (firstFrame s).length := by
      cases hq : firstFrame s with
      | nil => simp [hq] at h
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_tail]
    omega

private theorem unaryStep_iter (u : List Bool) (a k : ℕ) (hk : u.length ≤ k) :
    unaryStep^[k] (delimit u ++ encodeNat a) = delimit [] ++ encodeNat (a + u.length) := by
  induction k generalizing u a with
  | zero =>
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp
  | succ k ih =>
    cases u with
    | nil =>
      have hfix : unaryStep (delimit [] ++ encodeNat a) = delimit [] ++ encodeNat a := by
        simp [unaryStep]
      rw [Function.iterate_fixed hfix]
      simp
    | cons b u =>
      rw [Function.iterate_succ_apply]
      have hs : unaryStep (delimit (b :: u) ++ encodeNat a) = delimit u ++ encodeNat (a + 1) := by
        simp [unaryStep, firstFrame_delimit, afterFrame_delimit, incBits_encodeNat]
      rw [hs, ih u (a + 1) (by simpa using hk)]
      rw [show a + 1 + u.length = a + (u.length + 1) by omega]
      rfl

private def unaryToBin (u : List Bool) : List Bool :=
  afterFrame (unaryStep^[(bitEncode (delimit u ++ [])).length + 1] (delimit u ++ []))

private theorem polyUnaryToBin : IsPolyTime unaryToBin := by
  have hinit : IsPolyTime (fun u : List Bool => delimit u ++ []) :=
    polyPack ⟨Turing.idComputableInPolyTime _⟩ (polyConst [])
  have hiter := IsPolyTime.iterate polyUnaryStep 3 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_unaryStep t
    omega)
  exact (hinit.comp hiter).comp polyAfterFrame

private theorem unaryToBin_eq (u : List Bool) : unaryToBin u = encodeNat u.length := by
  unfold unaryToBin
  have hlen : u.length ≤ (bitEncode (delimit u ++ [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp [length_delimit]
    omega
  change afterFrame (unaryStep^[_] (delimit u ++ encodeNat 0)) = _
  rw [unaryStep_iter u 0 _ hlen]
  simp

/-! ### Extracting header fields from `encodeKG k n bits` -/

private def getKStep : Bool → Bool → Bool × List Bool
  | false, true => (false, [true])
  | false, false => (true, [])
  | true, _ => (true, [])

private def getK : List Bool → List Bool := scan getKStep (fun _ => []) false

private theorem polyGetK : IsPolyTime getK := polyScan _ _ _

private theorem getK_encodeKG (k n : ℕ) (bits : List Bool) :
    getK (encodeKG k n bits) = List.replicate k true := by
  have htrue (x : List Bool) : scan getKStep (fun _ => []) true x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, getKStep, ih]
  have hrep (r : List Bool) :
      scan getKStep (fun _ => []) false (List.replicate k true ++ false :: r) =
        List.replicate k true := by
    induction k with
    | zero => simp [scan, getKStep, htrue]
    | succ k ih => simp [List.replicate_succ, scan, getKStep, ih]
  exact hrep _

private def getNStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [true])
  | 1, false => (2, [])
  | 2, _ => (2, [])

private def getN : List Bool → List Bool := scan getNStep (fun _ => []) 0

private theorem polyGetN : IsPolyTime getN := polyScan _ _ _

private theorem getN_encodeKG (k n : ℕ) (bits : List Bool) :
    getN (encodeKG k n bits) = List.replicate n true := by
  have h2 (x : List Bool) : scan getNStep (fun _ => []) 2 x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, getNStep, ih]
  have h1 (m : ℕ) (r : List Bool) :
      scan getNStep (fun _ => []) 1 (List.replicate m true ++ false :: r) =
        List.replicate m true := by
    induction m with
    | zero => simp [scan, getNStep, h2]
    | succ m ih => simp [List.replicate_succ, scan, getNStep, ih]
  have h0 (m : ℕ) (r : List Bool) :
      scan getNStep (fun _ => []) 0 (List.replicate m true ++ false :: r) =
        scan getNStep (fun _ => []) 1 r := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, scan, getNStep, ih]
  exact (h0 k _).trans (h1 n bits)

private def getBitsStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, b => (2, [b])

private def getBits : List Bool → List Bool := scan getBitsStep (fun _ => []) 0

private theorem polyGetBits : IsPolyTime getBits := polyScan _ _ _

private theorem getBits_encodeKG (k n : ℕ) (bits : List Bool) :
    getBits (encodeKG k n bits) = bits := by
  have h2 (x : List Bool) : scan getBitsStep (fun _ => []) 2 x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, getBitsStep, ih]
  have h1 (m : ℕ) (r : List Bool) :
      scan getBitsStep (fun _ => []) 1 (List.replicate m true ++ false :: r) = r := by
    induction m with
    | zero => simp [scan, getBitsStep, h2]
    | succ m ih => simp [List.replicate_succ, scan, getBitsStep, ih]
  have h0 (m : ℕ) (r : List Bool) :
      scan getBitsStep (fun _ => []) 0 (List.replicate m true ++ false :: r) =
        scan getBitsStep (fun _ => []) 1 r := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, scan, getBitsStep, ih]
  exact (h0 k _).trans (h1 n bits)

private def filterTrue : List Bool → List Bool :=
  scan (fun () b => ((), if b then [true] else [])) (fun _ => []) ()

private theorem filterTrue_eq (xs : List Bool) :
    filterTrue xs = List.replicate (xs.filter id).length true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    unfold filterTrue at ih ⊢
    cases b <;> simp [scan, List.replicate_succ, ih]

private def getTrueBits (x : List Bool) : List Bool := filterTrue (getBits x)

private theorem polyGetTrueBits : IsPolyTime getTrueBits :=
  polyGetBits.comp (polyScan _ _ _)

private theorem getTrueBits_encodeKG (k n : ℕ) (bits : List Bool) :
    getTrueBits (encodeKG k n bits) = List.replicate (bits.filter id).length true := by
  rw [getTrueBits, getBits_encodeKG, filterTrue_eq]

/-! ### Bitstring encoding identities for lists and unit-weight edges -/

private def quadBits (p : List Bool) : List Bool :=
  p.flatMap fun c => [true, true, true, c]

private theorem delimit_bitEncode_edge (a b : ℕ) :
    delimit (bitEncode (a, b, 1)) =
      quadBits (encodeNat a) ++ [true, false] ++ quadBits (encodeNat b) ++
        [true, false, true, true, false] := by
  have h1 : bitEncode (a, b, 1) =
      delimit (encodeNat a) ++ (delimit (encodeNat b) ++ [true]) := by
    change delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode 1) = _
    rfl
  rw [h1, delimit_append, delimit_append]
  have hq (p : List Bool) :
      (delimit p).flatMap (fun c => [true, c]) = quadBits p ++ [true, false] := by
    rw [delimit_eq, List.flatMap_append]
    have hm : (p.flatMap fun c => [true, c]).flatMap (fun c => [true, c]) = quadBits p := by
      induction p with
      | nil => rfl
      | cons c p ih => simp [quadBits, ih]
    rw [hm]
    rfl
  rw [hq, hq]
  simp [delimit, List.append_assoc]

private def padSq (c : ℕ) (x : List Bool) : List Bool :=
  List.replicate (c * (x.length + 1) ^ 2) false

private theorem polyPadSq (c : ℕ) : IsPolyTime (padSq c) := by
  have h : IsPolyTime (fun x : List Bool =>
      List.replicate ((Polynomial.C c * (Polynomial.X + 1) ^ 2).eval x.length) false) :=
    polySize (Polynomial.C c * (Polynomial.X + 1) ^ 2)
  have heq : (fun x : List Bool =>
      List.replicate ((Polynomial.C c * (Polynomial.X + 1) ^ 2).eval x.length) false) =
      padSq c := by
    funext x
    simp [padSq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
  rwa [heq] at h

/-! ### Emitter 1: terminal list `[0, n + 1, ..., n + m]` -/

private def pack5 (a b c d e : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++ e)))

private def termStep (s : List Bool) : List Bool :=
  let rem := frameN 0 s
  let bL := frameN 1 s
  let bR := frameN 2 s
  let pad := frameN 3 s
  let acc := afterN 4 s
  if rem.isEmpty then s
  else if !bR.isEmpty then
    let c := bR.headD false
    pack5 rem (bL ++ [c]) bR.tail pad (acc ++ [true, c])
  else
    pack5 rem.tail [] (incBits bL) pad (acc ++ [false])

private theorem polyTermStep : IsPolyTime termStep := by
  have h0 := polyFrameN 0
  have h1 := polyFrameN 1
  have h2 := polyFrameN 2
  have h3 := polyFrameN 3
  have h4 := polyAfterN 4
  have hc : IsPolyTime fun s => [((frameN 2 s).headD false)] :=
    (polyHead h2).comp isPolyTime_singleton
  have htc : IsPolyTime fun s => [true, (frameN 2 s).headD false] :=
    polyAppend (polyConst [true]) hc
  have hbr1 : IsPolyTime fun s =>
      pack5 (frameN 0 s) (frameN 1 s ++ [(frameN 2 s).headD false]) (frameN 2 s).tail (frameN 3 s)
        (afterN 4 s ++ [true, (frameN 2 s).headD false]) :=
    polyPack h0 (polyPack (polyAppend h1 hc)
      (polyPack (h2.comp polyTail) (polyPack h3 (polyAppend h4 htc))))
  have hbr2 : IsPolyTime fun s =>
      pack5 (frameN 0 s).tail [] (incBits (frameN 1 s)) (frameN 3 s) (afterN 4 s ++ [false]) :=
    polyPack (h0.comp polyTail) (polyPack (polyConst [])
      (polyPack (h1.comp polyIncBits) (polyPack h3 (polyAppend h4 (polyConst [false])))))
  exact polyIte (h0.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyIte (polyNotB (h2.comp polyIsEmpty)) hbr1 hbr2)

private theorem length_termStep (s : List Bool) : (termStep s).length ≤ s.length + 7 := by
  unfold termStep
  dsimp only
  split_ifs with h0 h2
  · omega
  · have l0 := length_frameN_afterN 0 s
    have l1 := length_frameN_afterN 1 s
    have l2 := length_frameN_afterN 2 s
    have l3 := length_frameN_afterN 3 s
    have hpos : 0 < (frameN 2 s).length := by
      cases hq : frameN 2 s with
      | nil => simp [hq] at h2
      | cons _ _ => simp
    simp only [pack5, List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail, afterN] at l0 l1 l2 l3 ⊢
    omega
  · have l0 := length_frameN_afterN 0 s
    have l1 := length_frameN_afterN 1 s
    have l2 := length_frameN_afterN 2 s
    have l3 := length_frameN_afterN 3 s
    have hi := length_incBits (frameN 1 s)
    simp only [pack5, List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail, afterN] at l0 l1 l2 l3 ⊢
    omega

private theorem termStep_stream (r0 : Bool) (rem bL bR pad acc : List Bool) :
    termStep^[bR.length] (pack5 (r0 :: rem) bL bR pad acc) =
      pack5 (r0 :: rem) (bL ++ bR) [] pad (acc ++ bR.flatMap fun c => [true, c]) := by
  induction bR generalizing bL acc with
  | nil => simp
  | cons c bR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : termStep (pack5 (r0 :: rem) bL (c :: bR) pad acc) =
        pack5 (r0 :: rem) (bL ++ [c]) bR pad (acc ++ [true, c]) := by
      simp [termStep, pack5, frameN, afterN]
    rw [hs, ih]
    simp [List.append_assoc]

private theorem termStep_one (r0 : Bool) (rem pad acc : List Bool) (v : ℕ) :
    termStep^[(encodeNat v).length + 1] (pack5 (r0 :: rem) [] (encodeNat v) pad acc) =
      pack5 rem [] (encodeNat (v + 1)) pad (acc ++ delimit (encodeNat v)) := by
  rw [Function.iterate_succ_apply', termStep_stream]
  have hs : termStep (pack5 (r0 :: rem) ([] ++ encodeNat v) [] pad
      (acc ++ (encodeNat v).flatMap fun c => [true, c])) =
      pack5 rem [] (incBits (encodeNat v)) pad
        ((acc ++ (encodeNat v).flatMap fun c => [true, c]) ++ [false]) := by
    simp [termStep, pack5, frameN, afterN]
  rw [hs, incBits_encodeNat, List.append_assoc, ← delimit_eq]

private theorem termStep_many (m v : ℕ) (pad acc : List Bool) (t : ℕ)
    (ht : m * (v + m + 1) ≤ t) :
    termStep^[t] (pack5 (List.replicate m true) [] (encodeNat v) pad acc) =
      pack5 [] [] (encodeNat (v + m)) pad (acc ++ bitEncode (List.range' v m)) := by
  induction m generalizing v acc t with
  | zero =>
    have hfix : termStep (pack5 [] [] (encodeNat v) pad acc) =
        pack5 [] [] (encodeNat v) pad acc := by
      simp [termStep, pack5, frameN, afterN]
    simp only [List.replicate_zero, Nat.add_zero, List.range'_zero]
    rw [Function.iterate_fixed hfix]
    change _ = pack5 [] [] (encodeNat v) pad (acc ++ [])
    simp
  | succ m ih =>
    have hlen : (encodeNat v).length ≤ v := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat, Nat.size_le]
      exact Nat.lt_two_pow_self
    have hstep_le : (encodeNat v).length + 1 ≤ t := by nlinarith
    have hsum_le : ((encodeNat v).length + 1) + m * ((v + 1) + m + 1) ≤
        (m + 1) * (v + (m + 1) + 1) := by nlinarith
    have hrem : m * ((v + 1) + m + 1) ≤ t - ((encodeNat v).length + 1) := by omega
    rw [show t = (t - ((encodeNat v).length + 1)) + ((encodeNat v).length + 1) by omega,
      Function.iterate_add_apply, List.replicate_succ, termStep_one, ih (v + 1) _ _ hrem]
    rw [List.range'_succ]
    have henc : bitEncode (v :: List.range' (v + 1) m) =
        delimit (encodeNat v) ++ bitEncode (List.range' (v + 1) m) := rfl
    rw [henc, List.append_assoc, show v + 1 + m = v + (m + 1) by omega]

private def termInit (x : List Bool) : List Bool :=
  pack5 (getTrueBits x) [] (incBits (unaryToBin (getN x))) (padSq 2 x) (delimit (encodeNat 0))

private def emitTerms (x : List Bool) : List Bool :=
  afterN 4 (termStep^[(bitEncode (termInit x)).length + 1] (termInit x))

private theorem polyEmitTerms : IsPolyTime emitTerms := by
  have hinit : IsPolyTime termInit :=
    polyPack polyGetTrueBits (polyPack (polyConst [])
      (polyPack ((polyGetN.comp polyUnaryToBin).comp polyIncBits)
        (polyPack (polyPadSq 2) (polyConst (delimit (encodeNat 0))))))
  have hiter := IsPolyTime.iterate polyTermStep 21 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_termStep t
    omega)
  exact (hinit.comp hiter).comp (polyAfterN 4)

private theorem emitTerms_encodeKG (k n : ℕ) (bits : List Bool) :
    emitTerms (encodeKG k n bits) = bitEncode (termList n (bits.filter id).length) := by
  set x := encodeKG k n bits
  set m := (bits.filter id).length
  have hxlen : x.length = k + n + bits.length + 2 := by
    simp [x, encodeKG]; omega
  have hml : m ≤ bits.length := List.length_filter_le id bits
  have hinit_eq : termInit x = pack5 (List.replicate m true) [] (encodeNat (n + 1))
      (padSq 2 x) (delimit (encodeNat 0)) := by
    unfold termInit
    rw [getTrueBits_encodeKG, getN_encodeKG, unaryToBin_eq, List.length_replicate,
      incBits_encodeNat]
  unfold emitTerms
  rw [hinit_eq]
  have hsteps : m * ((n + 1) + m + 1) ≤
      (bitEncode (pack5 (List.replicate m true) [] (encodeNat (n + 1))
        (padSq 2 x) (delimit (encodeNat 0)))).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [pack5, padSq, List.length_append, length_delimit, List.length_replicate]
    nlinarith
  rw [termStep_many m (n + 1) _ _ _ hsteps]
  simp only [pack5, afterN, afterFrame_delimit]
  rfl

/-! ### Emitter 2: clique edges `(a, b, 1)` for `0 ≤ a < b ≤ n` -/

private def pack8 (a b c d e f g h : List Bool) : List Bool :=
  delimit a ++ (delimit b ++ (delimit c ++ (delimit d ++
    (delimit e ++ (delimit f ++ (delimit g ++ h))))))

private def cliqueStep (s : List Bool) : List Bool :=
  let ph := frameN 0 s
  let nB := frameN 1 s
  let aL := frameN 2 s
  let aR := frameN 3 s
  let bL := frameN 4 s
  let bR := frameN 5 s
  let pad := frameN 6 s
  let acc := afterN 7 s
  if ph.isEmpty then s
  else if !ph.headD false then
    if !aR.isEmpty then
      let c := aR.headD false
      pack8 ph nB (aL ++ [c]) aR.tail bL bR pad (acc ++ [true, true, true, c])
    else
      pack8 [true] nB aL [] bL bR pad (acc ++ [true, false])
  else
    if !bR.isEmpty then
      let c := bR.headD false
      pack8 ph nB aL aR (bL ++ [c]) bR.tail pad (acc ++ [true, true, true, c])
    else
      let acc' := acc ++ [true, false, true, true, false]
      if decide (decodeNat (incBits aL) < decodeNat bL) then
        pack8 [false] nB [] (incBits aL) [] bL pad acc'
      else if decide (decodeNat bL < decodeNat nB) then
        pack8 [false] nB [] [] [] (incBits bL) pad acc'
      else
        pack8 [] nB [] [] [] [] pad acc'

private theorem polyCliqueStep : IsPolyTime cliqueStep := by
  have h0 := polyFrameN 0
  have h1 := polyFrameN 1
  have h2 := polyFrameN 2
  have h3 := polyFrameN 3
  have h4 := polyFrameN 4
  have h5 := polyFrameN 5
  have h6 := polyFrameN 6
  have h7 := polyAfterN 7
  have hca : IsPolyTime fun s => [(frameN 3 s).headD false] :=
    (polyHead h3).comp isPolyTime_singleton
  have hqa : IsPolyTime fun s => [true, true, true, (frameN 3 s).headD false] :=
    polyAppend (polyConst [true, true, true]) hca
  have hcb : IsPolyTime fun s => [(frameN 5 s).headD false] :=
    (polyHead h5).comp isPolyTime_singleton
  have hqb : IsPolyTime fun s => [true, true, true, (frameN 5 s).headD false] :=
    polyAppend (polyConst [true, true, true]) hcb
  have hacc' : IsPolyTime fun s => afterN 7 s ++ [true, false, true, true, false] :=
    polyAppend h7 (polyConst [true, false, true, true, false])
  have ha1 := polyPack h0 (polyPack h1 (polyPack (polyAppend h2 hca)
    (polyPack (h3.comp polyTail) (polyPack h4 (polyPack h5 (polyPack h6 (polyAppend h7 hqa)))))))
  have ha2 := polyPack (polyConst [true]) (polyPack h1 (polyPack h2
    (polyPack (polyConst []) (polyPack h4 (polyPack h5 (polyPack h6
      (polyAppend h7 (polyConst [true, false]))))))))
  have hb1 := polyPack h0 (polyPack h1 (polyPack h2 (polyPack h3
    (polyPack (polyAppend h4 hcb)
      (polyPack (h5.comp polyTail) (polyPack h6 (polyAppend h7 hqb)))))))
  have hb2a := polyPack (polyConst [false]) (polyPack h1 (polyPack (polyConst [])
    (polyPack (h2.comp polyIncBits) (polyPack (polyConst []) (polyPack h4 (polyPack h6 hacc'))))))
  have hb2b := polyPack (polyConst [false]) (polyPack h1 (polyPack (polyConst [])
    (polyPack (polyConst []) (polyPack (polyConst [])
      (polyPack (h4.comp polyIncBits) (polyPack h6 hacc'))))))
  have hb2c := polyPack (polyConst []) (polyPack h1 (polyPack (polyConst [])
    (polyPack (polyConst []) (polyPack (polyConst []) (polyPack (polyConst [])
      (polyPack h6 hacc'))))))
  have hlt1 := polyNatLt (h2.comp polyIncBits) h4
  have hlt2 := polyNatLt h4 h1
  exact polyIte (h0.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyIte (polyNotB (polyHead h0))
      (polyIte (polyNotB (h3.comp polyIsEmpty)) ha1 ha2)
      (polyIte (polyNotB (h5.comp polyIsEmpty)) hb1
        (polyIte hlt1 hb2a (polyIte hlt2 hb2b hb2c))))

private theorem length_cliqueStep (s : List Bool) : (cliqueStep s).length ≤ s.length + 18 := by
  have l0 := length_frameN_afterN 0 s
  have l1 := length_frameN_afterN 1 s
  have l2 := length_frameN_afterN 2 s
  have l3 := length_frameN_afterN 3 s
  have l4 := length_frameN_afterN 4 s
  have l5 := length_frameN_afterN 5 s
  have l6 := length_frameN_afterN 6 s
  have hi2 := length_incBits (frameN 2 s)
  have hi4 := length_incBits (frameN 4 s)
  unfold cliqueStep
  dsimp only
  split_ifs with h0 hph ha hb hlt1 hlt2
  · omega
  · have hpos : 0 < (frameN 3 s).length := by
      cases hq : frameN 3 s with | nil => simp [hq] at ha | cons _ _ => simp
    simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail, afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega
  · simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega
  · have hpos : 0 < (frameN 5 s).length := by
      cases hq : frameN 5 s with | nil => simp [hq] at hb | cons _ _ => simp
    simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail, afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega
  · simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega
  · simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega
  · simp only [pack8, List.length_append, length_delimit, List.length_cons, List.length_nil,
      afterN] at l0 l1 l2 l3 l4 l5 l6 ⊢
    omega

private theorem cliqueStep_stream_a (nB aL aR bL bR pad acc : List Bool) :
    cliqueStep^[aR.length] (pack8 [false] nB aL aR bL bR pad acc) =
      pack8 [false] nB (aL ++ aR) [] bL bR pad (acc ++ quadBits aR) := by
  induction aR generalizing aL acc with
  | nil => simp [quadBits]
  | cons c aR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : cliqueStep (pack8 [false] nB aL (c :: aR) bL bR pad acc) =
        pack8 [false] nB (aL ++ [c]) aR bL bR pad (acc ++ [true, true, true, c]) := by
      simp [cliqueStep, pack8, frameN, afterN]
    rw [hs, ih]
    simp [quadBits, List.append_assoc]

private theorem cliqueStep_stream_b (nB aL bL bR pad acc : List Bool) :
    cliqueStep^[bR.length] (pack8 [true] nB aL [] bL bR pad acc) =
      pack8 [true] nB aL [] (bL ++ bR) [] pad (acc ++ quadBits bR) := by
  induction bR generalizing bL acc with
  | nil => simp [quadBits]
  | cons c bR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : cliqueStep (pack8 [true] nB aL [] bL (c :: bR) pad acc) =
        pack8 [true] nB aL [] (bL ++ [c]) bR pad (acc ++ [true, true, true, c]) := by
      simp [cliqueStep, pack8, frameN, afterN]
    rw [hs, ih]
    simp [quadBits, List.append_assoc]

private theorem cliqueStep_one_edge (n a b : ℕ) (pad acc : List Bool) :
    cliqueStep^[(encodeNat a).length + 1 + (encodeNat b).length + 1]
      (pack8 [false] (encodeNat n) [] (encodeNat a) [] (encodeNat b) pad acc) =
      let acc' := acc ++ delimit (bitEncode (a, b, 1))
      if a + 1 < b then
        pack8 [false] (encodeNat n) [] (encodeNat (a + 1)) [] (encodeNat b) pad acc'
      else if b < n then
        pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat (b + 1)) pad acc'
      else
        pack8 [] (encodeNat n) [] [] [] [] pad acc' := by
  rw [show (encodeNat a).length + 1 + (encodeNat b).length + 1 =
      ((encodeNat b).length + 1) + ((encodeNat a).length + 1) by omega,
    Function.iterate_add_apply,
    Function.iterate_succ_apply' (n := (encodeNat a).length), cliqueStep_stream_a]
  have hs1 : cliqueStep (pack8 [false] (encodeNat n) ([] ++ encodeNat a) [] [] (encodeNat b) pad
      (acc ++ quadBits (encodeNat a))) =
      pack8 [true] (encodeNat n) (encodeNat a) [] [] (encodeNat b) pad
        (acc ++ quadBits (encodeNat a) ++ [true, false]) := by
    simp [cliqueStep, pack8, frameN, afterN]
  rw [hs1, Function.iterate_succ_apply', cliqueStep_stream_b]
  have hdec (m : ℕ) : decodeNat (encodeNat m) = m := decode_encodeNat m
  have hs2 : cliqueStep (pack8 [true] (encodeNat n) (encodeNat a) [] ([] ++ encodeNat b) [] pad
      (acc ++ quadBits (encodeNat a) ++ [true, false] ++ quadBits (encodeNat b))) =
      let acc' := acc ++ delimit (bitEncode (a, b, 1))
      if a + 1 < b then
        pack8 [false] (encodeNat n) [] (encodeNat (a + 1)) [] (encodeNat b) pad acc'
      else if b < n then
        pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat (b + 1)) pad acc'
      else
        pack8 [] (encodeNat n) [] [] [] [] pad acc' := by
    simp only [cliqueStep, pack8, frameN, afterN, firstFrame_delimit, afterFrame_delimit,
      List.nil_append, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, Bool.not_true, incBits_encodeNat, hdec, decide_eq_true_eq]
    rw [delimit_bitEncode_edge]
    simp only [List.append_assoc]
    rfl
  exact hs2

private theorem cliqueStep_row (n b a d : ℕ) (hbn : b ≤ n) (had : a + d = b)
    (hd : 1 ≤ d) (pad acc : List Bool) :
    ∃ s ≤ d * (2 * n + 2),
      cliqueStep^[s] (pack8 [false] (encodeNat n) [] (encodeNat a) [] (encodeNat b) pad acc) =
        let acc' := acc ++ bitEncode ((List.range' a d).map fun x => (x, b, 1))
        if b < n then
          pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat (b + 1)) pad acc'
        else
          pack8 [] (encodeNat n) [] [] [] [] pad acc' := by
  induction d generalizing a acc with
  | zero => omega
  | succ d ih =>
    have ha_le : (encodeNat a).length ≤ n := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    have hb_le : (encodeNat b).length ≤ n := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans hbn
    have h1 := cliqueStep_one_edge n a b pad acc
    cases d with
    | zero =>
      have hnot : ¬ a + 1 < b := by omega
      simp only [hnot, ↓reduceIte] at h1
      refine ⟨(encodeNat a).length + 1 + (encodeNat b).length + 1, by omega, ?_⟩
      rw [h1]
      have henc : bitEncode ((List.range' a 1).map fun x => (x, b, 1)) =
          delimit (bitEncode (a, b, 1)) := by
        change delimit (bitEncode (a, b, 1)) ++ [] = _
        simp
      simp only [henc]
    | succ d =>
      have hlt : a + 1 < b := by omega
      simp only [hlt, ↓reduceIte] at h1
      obtain ⟨s', hs', hrun'⟩ := ih (a + 1) (by omega) (by omega)
        (acc ++ delimit (bitEncode (a, b, 1)))
      refine ⟨s' + ((encodeNat a).length + 1 + (encodeNat b).length + 1), by nlinarith, ?_⟩
      rw [Function.iterate_add_apply, h1, hrun']
      have henc : bitEncode ((List.range' a (d + 2)).map fun x => (x, b, 1)) =
          delimit (bitEncode (a, b, 1)) ++
            bitEncode ((List.range' (a + 1) (d + 1)).map fun x => (x, b, 1)) := by
        rw [List.range'_succ, List.map_cons]
        rfl
      simp only [henc, List.append_assoc]

private theorem cliqueStep_all (n : ℕ) (hn : 1 ≤ n) (pad acc : List Bool) :
    ∃ s ≤ (n * (n + 1) / 2) * (2 * n + 2),
      cliqueStep^[s] (pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat 1) pad acc) =
        pack8 [] (encodeNat n) [] [] [] [] pad (acc ++ bitEncode (cliqueEdges n)) := by
  have hgo : ∀ (r b0 : ℕ), b0 + r = n → 1 ≤ r →
      ∃ s ≤ (r * (2 * b0 + r + 1) / 2) * (2 * n + 2),
        cliqueStep^[s]
          (pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat (b0 + 1)) pad acc) =
          pack8 [] (encodeNat n) [] [] [] [] pad
            (acc ++ bitEncode (((List.range' b0 r).flatMap fun j =>
              (List.range (j + 1)).map fun a => (a, j + 1, 1)))) := by
    intro r
    induction r generalizing acc with
    | zero => intro _ _ hr; omega
    | succ r ih =>
      intro b0 hbr _
      obtain ⟨s1, hs1, hrun1⟩ := cliqueStep_row n (b0 + 1) 0 (b0 + 1)
        (by omega) (by omega) (by omega) pad acc
      have hrg : List.range' 0 (b0 + 1) = List.range (b0 + 1) := by
        rw [List.range'_eq_map_range]; simp
      rw [hrg] at hrun1
      cases r with
      | zero =>
        have hnot : ¬ b0 + 1 < n := by omega
        simp only [hnot, ↓reduceIte] at hrun1
        refine ⟨s1, ?_, ?_⟩
        · have heq : 1 * (2 * b0 + 1 + 1) / 2 = b0 + 1 := by omega
          rw [heq]; exact hs1
        · simpa [List.range'_succ] using hrun1
      | succ r =>
        have hlt : b0 + 1 < n := by omega
        simp only [hlt, ↓reduceIte] at hrun1
        obtain ⟨s2, hs2, hrun2⟩ := ih
          (acc ++ bitEncode ((List.range (b0 + 1)).map fun x => (x, b0 + 1, 1)))
          (b0 + 1) (by omega) (by omega)
        refine ⟨s2 + s1, ?_, ?_⟩
        · have hdiv : (b0 + 1) + (r + 1) * (2 * (b0 + 1) + (r + 1) + 1) / 2 =
              (r + 2) * (2 * b0 + (r + 2) + 1) / 2 := by
            have heven1 : 2 ∣ (r + 1) * (2 * (b0 + 1) + (r + 1) + 1) := by
              rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact dvd_mul_of_dvd_right ⟨b0 + t + 2, by omega⟩ _
              · exact dvd_mul_of_dvd_left ⟨t + 1, by omega⟩ _
            have heven2 : 2 ∣ (r + 2) * (2 * b0 + (r + 2) + 1) := by
              rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact dvd_mul_of_dvd_left ⟨t + 1, by omega⟩ _
              · exact dvd_mul_of_dvd_right ⟨b0 + t + 2, by omega⟩ _
            obtain ⟨q1, hq1⟩ := heven1
            obtain ⟨q2, hq2⟩ := heven2
            rw [hq1, hq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
            nlinarith
          calc s2 + s1
              ≤ ((r + 1) * (2 * (b0 + 1) + (r + 1) + 1) / 2) * (2 * n + 2) +
                (b0 + 1) * (2 * n + 2) := Nat.add_le_add hs2 hs1
            _ = ((b0 + 1) + (r + 1) * (2 * (b0 + 1) + (r + 1) + 1) / 2) * (2 * n + 2) := by ring
            _ = ((r + 2) * (2 * b0 + (r + 2) + 1) / 2) * (2 * n + 2) := by rw [hdiv]
        · rw [Function.iterate_add_apply, hrun1, hrun2]
          simp only [List.range'_succ, List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append,
            List.append_assoc]
  obtain ⟨s, hs, hrun⟩ := hgo n 0 (by omega) hn
  refine ⟨s, by simpa using hs, ?_⟩
  have hrg : List.range' 0 n = List.range n := by rw [List.range'_eq_map_range]; simp
  simpa [hrg, cliqueEdges] using hrun

private def cliqueInit (x : List Bool) : List Bool :=
  pack8 [false] (unaryToBin (getN x)) [] [] [] [true] (padSq 2 x) []

private theorem polyCliqueInit : IsPolyTime cliqueInit :=
  polyPack (polyConst [false]) (polyPack (polyGetN.comp polyUnaryToBin)
    (polyPack (polyConst []) (polyPack (polyConst []) (polyPack (polyConst [])
      (polyPack (polyConst [true]) (polyPack (polyPadSq 2) (polyConst [])))))))

private def cliqueIter (b : List Bool) : List Bool :=
  cliqueStep^[(bitEncode b).length + 1] b

private theorem polyCliqueIter : IsPolyTime cliqueIter :=
  IsPolyTime.iterate polyCliqueStep 54 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_cliqueStep t
    omega)

private def emitCliqueBody : List Bool → List Bool :=
  afterN 7 ∘ cliqueIter ∘ cliqueInit

private theorem polyEmitCliqueBody : IsPolyTime emitCliqueBody :=
  (polyCliqueInit.comp polyCliqueIter).comp (polyAfterN 7)

private def emitClique (x : List Bool) : List Bool :=
  if (getN x).isEmpty then [] else emitCliqueBody x

private theorem polyEmitClique : IsPolyTime emitClique :=
  polyIte (polyGetN.comp polyIsEmpty) (polyConst []) polyEmitCliqueBody

private theorem emitClique_encodeKG (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) :
    emitClique (encodeKG k n bits) = bitEncode (cliqueEdges n) := by
  set x := encodeKG k n bits
  have hxlen : x.length = k + n + bits.length + 2 := by
    simp [x, encodeKG]; omega
  unfold emitClique emitCliqueBody cliqueIter
  simp only [Function.comp_apply]
  rw [getN_encodeKG]
  cases n with
  | zero => rfl
  | succ n0 =>
    simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    set n := n0 + 1
    have hinit_eq : cliqueInit x =
        pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat 1) (padSq 2 x) [] := by
      unfold cliqueInit
      rw [getN_encodeKG, unaryToBin_eq, List.length_replicate]
      rfl
    rw [hinit_eq]
    obtain ⟨s, hs, hrun⟩ := cliqueStep_all n (by omega) (padSq 2 x) []
    have htri : n * (n + 1) / 2 ≤ x.length := by
      have hp := length_pairs n
      have h2 := two_mul_length_pairs n
      have : n * (n + 1) = 2 * n + n * (n - 1) := by
        cases n with | zero => omega | succ m => simp; ring
      omega
    set N := (bitEncode (pack8 [false] (encodeNat n) [] (encodeNat 0) [] (encodeNat 1)
        (padSq 2 x) [])).length + 1
    have htot : s ≤ N := by
      dsimp only [N]
      rw [length_bitEncode_bits]
      simp only [pack8, padSq, List.length_append, length_delimit, List.length_replicate]
      nlinarith
    have hfix : cliqueStep (pack8 [] (encodeNat n) [] [] [] [] (padSq 2 x)
        ([] ++ bitEncode (cliqueEdges n))) =
        pack8 [] (encodeNat n) [] [] [] [] (padSq 2 x) ([] ++ bitEncode (cliqueEdges n)) := by
      simp [cliqueStep, pack8, frameN, afterN]
    rw [show N = (N - s) + s by omega, Function.iterate_add_apply, hrun,
      Function.iterate_fixed hfix]
    simp [pack8, afterN]

/-! ### Emitter 3: incidence edges `(i + 1, n + 1 + t, 1), (j + 1, n + 1 + t, 1)` -/

private def pack14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) : List Bool :=
  delimit a0 ++ (delimit a1 ++ (delimit a2 ++ (delimit a3 ++ (delimit a4 ++ (delimit a5 ++
    (delimit a6 ++ (delimit a7 ++ (delimit a8 ++ (delimit a9 ++ (delimit a10 ++
      (delimit a11 ++ (delimit a12 ++ a13))))))))))))

private def ph0 : List Bool := [false, false, false]
private def ph1 : List Bool := [false, false, true]
private def ph2 : List Bool := [false, true, false]
private def ph3 : List Bool := [false, true, true]
private def ph4 : List Bool := [true, false, false]
private def ph5 : List Bool := [true, false, true]
private def ph6 : List Bool := [true, true, false]

private def stepPh0 (bs rL rD jU jD jS jB iL iR wL wR pad acc s : List Bool) : List Bool :=
  if bs.isEmpty then s
  else if bs.headD false then
    pack14 ph1 bs rL rD jU jD [] [] iL iR wL wR pad acc
  else
    pack14 ph6 bs rL rD jU jD jS jB iL iR wL wR pad acc

private def stepPh1 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if !jU.isEmpty then
    pack14 ph1 bs rL rD jU.tail jD (true :: jS) (incBits jB) iL iR wL wR pad acc
  else
    pack14 ph2 bs rL rD jS jD [] jB iL iR wL wR pad acc

private def stepPh2 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if !iR.isEmpty then
    let c := iR.headD false
    pack14 ph2 bs rL rD jU jD jS jB (iL ++ [c]) iR.tail wL wR pad
      (acc ++ [true, true, true, c])
  else
    pack14 ph3 bs rL rD jU jD jS jB [] iL wL wR pad (acc ++ [true, false])

private def stepPh3 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if !wR.isEmpty then
    let c := wR.headD false
    pack14 ph3 bs rL rD jU jD jS jB iL iR (wL ++ [c]) wR.tail pad
      (acc ++ [true, true, true, c])
  else
    pack14 ph4 bs rL rD jU jD jS jB iL iR [] wL pad
      (acc ++ [true, false, true, true, false])

private def stepPh4 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if !jB.isEmpty then
    let c := jB.headD false
    pack14 ph4 bs rL rD jU jD jS jB.tail iL iR wL wR pad
      (acc ++ [true, true, true, c])
  else
    pack14 ph5 bs rL rD jU jD jS [] iL iR wL wR pad (acc ++ [true, false])

private def stepPh5 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if !wR.isEmpty then
    let c := wR.headD false
    pack14 ph5 bs rL rD jU jD jS jB iL iR (wL ++ [c]) wR.tail pad
      (acc ++ [true, true, true, c])
  else
    pack14 ph6 bs rL rD jU jD jS jB iL iR [] (incBits wL) pad
      (acc ++ [true, false, true, true, false])

private def stepPh6 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) : List Bool :=
  if rL.tail.isEmpty then
    pack14 ph0 bs.tail rD [] (jD ++ jU) [] jS jB iL (incBits iR) wL wR pad acc
  else
    pack14 ph0 bs.tail rL.tail (true :: rD) jU.tail (true :: jD) jS jB iL iR wL wR pad acc

private def incStepBody (ph bs rL rD jU jD jS jB iL iR wL wR pad acc s : List Bool) : List Bool :=
  let b0 := ph.headD false
  let b1 := ph.tail.headD false
  let b2 := ph.tail.tail.headD false
  if !b0 then
    if !b1 then
      if !b2 then stepPh0 bs rL rD jU jD jS jB iL iR wL wR pad acc s
      else stepPh1 bs rL rD jU jD jS jB iL iR wL wR pad acc
    else
      if !b2 then stepPh2 bs rL rD jU jD jS jB iL iR wL wR pad acc
      else stepPh3 bs rL rD jU jD jS jB iL iR wL wR pad acc
  else
    if !b1 then
      if !b2 then stepPh4 bs rL rD jU jD jS jB iL iR wL wR pad acc
      else stepPh5 bs rL rD jU jD jS jB iL iR wL wR pad acc
    else
      stepPh6 bs rL rD jU jD jS jB iL iR wL wR pad acc

private def incStepM (s : List Bool) : List Bool :=
  incStepBody (frameN 0 s) (frameN 1 s) (frameN 2 s) (frameN 3 s) (frameN 4 s) (frameN 5 s)
    (frameN 6 s) (frameN 7 s) (frameN 8 s) (frameN 9 s) (frameN 10 s) (frameN 11 s)
    (frameN 12 s) (afterN 13 s) s

private theorem polyPack14 {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 : List Bool → List Bool}
    (h0 : IsPolyTime f0) (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) (h3 : IsPolyTime f3)
    (h4 : IsPolyTime f4) (h5 : IsPolyTime f5) (h6 : IsPolyTime f6) (h7 : IsPolyTime f7)
    (h8 : IsPolyTime f8) (h9 : IsPolyTime f9) (h10 : IsPolyTime f10) (h11 : IsPolyTime f11)
    (h12 : IsPolyTime f12) (h13 : IsPolyTime f13) :
    IsPolyTime fun s => pack14 (f0 s) (f1 s) (f2 s) (f3 s) (f4 s) (f5 s) (f6 s)
      (f7 s) (f8 s) (f9 s) (f10 s) (f11 s) (f12 s) (f13 s) :=
  polyPack h0 (polyPack h1 (polyPack h2 (polyPack h3 (polyPack h4 (polyPack h5 (polyPack h6
    (polyPack h7 (polyPack h8 (polyPack h9 (polyPack h10 (polyPack h11 (polyPack h12 h13))))))))))))

private theorem polyIncStepM : IsPolyTime incStepM := by
  have f0 := polyFrameN 0
  have f1 := polyFrameN 1
  have f2 := polyFrameN 2
  have f3 := polyFrameN 3
  have f4 := polyFrameN 4
  have f5 := polyFrameN 5
  have f6 := polyFrameN 6
  have f7 := polyFrameN 7
  have f8 := polyFrameN 8
  have f9 := polyFrameN 9
  have f10 := polyFrameN 10
  have f11 := polyFrameN 11
  have f12 := polyFrameN 12
  have f13 := polyAfterN 13
  have hb0 := polyHead f0
  have hb1 := polyHead (f0.comp polyTail)
  have hb2 := polyHead ((f0.comp polyTail).comp polyTail)
  have hc9 := (polyHead f9).comp isPolyTime_singleton
  have hq9 := polyAppend (polyConst [true, true, true]) hc9
  have hc11 := (polyHead f11).comp isPolyTime_singleton
  have hq11 := polyAppend (polyConst [true, true, true]) hc11
  have hc7 := (polyHead f7).comp isPolyTime_singleton
  have hq7 := polyAppend (polyConst [true, true, true]) hc7
  have hT := polyConst [true]
  have hE := polyConst []
  have hTF := polyConst [true, false]
  have hEND := polyConst [true, false, true, true, false]
  have hp0 := polyIte (f1.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyIte (polyHead f1)
      (polyPack14 (polyConst ph1) f1 f2 f3 f4 f5 hE hE f8 f9 f10 f11 f12 f13)
      (polyPack14 (polyConst ph6) f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13))
  have hp1 := polyIte (polyNotB (f4.comp polyIsEmpty))
    (polyPack14 (polyConst ph1) f1 f2 f3 (f4.comp polyTail) f5 (polyAppend hT f6)
      (f7.comp polyIncBits) f8 f9 f10 f11 f12 f13)
    (polyPack14 (polyConst ph2) f1 f2 f3 f6 f5 hE f7 f8 f9 f10 f11 f12 f13)
  have hp2 := polyIte (polyNotB (f9.comp polyIsEmpty))
    (polyPack14 (polyConst ph2) f1 f2 f3 f4 f5 f6 f7 (polyAppend f8 hc9) (f9.comp polyTail)
      f10 f11 f12 (polyAppend f13 hq9))
    (polyPack14 (polyConst ph3) f1 f2 f3 f4 f5 f6 f7 hE f8 f10 f11 f12 (polyAppend f13 hTF))
  have hp3 := polyIte (polyNotB (f11.comp polyIsEmpty))
    (polyPack14 (polyConst ph3) f1 f2 f3 f4 f5 f6 f7 f8 f9 (polyAppend f10 hc11)
      (f11.comp polyTail) f12 (polyAppend f13 hq11))
    (polyPack14 (polyConst ph4) f1 f2 f3 f4 f5 f6 f7 f8 f9 hE f10 f12 (polyAppend f13 hEND))
  have hp4 := polyIte (polyNotB (f7.comp polyIsEmpty))
    (polyPack14 (polyConst ph4) f1 f2 f3 f4 f5 f6 (f7.comp polyTail) f8 f9 f10 f11 f12
      (polyAppend f13 hq7))
    (polyPack14 (polyConst ph5) f1 f2 f3 f4 f5 f6 hE f8 f9 f10 f11 f12 (polyAppend f13 hTF))
  have hp5 := polyIte (polyNotB (f11.comp polyIsEmpty))
    (polyPack14 (polyConst ph5) f1 f2 f3 f4 f5 f6 f7 f8 f9 (polyAppend f10 hc11)
      (f11.comp polyTail) f12 (polyAppend f13 hq11))
    (polyPack14 (polyConst ph6) f1 f2 f3 f4 f5 f6 f7 f8 f9 hE (f10.comp polyIncBits) f12
      (polyAppend f13 hEND))
  have hp6 := polyIte ((f2.comp polyTail).comp polyIsEmpty)
    (polyPack14 (polyConst ph0) (f1.comp polyTail) f3 hE (polyAppend f5 f4) hE f6 f7 f8
      (f9.comp polyIncBits) f10 f11 f12 f13)
    (polyPack14 (polyConst ph0) (f1.comp polyTail) (f2.comp polyTail) (polyAppend hT f3)
      (f4.comp polyTail) (polyAppend hT f5) f6 f7 f8 f9 f10 f11 f12 f13)
  exact polyIte (polyNotB hb0)
    (polyIte (polyNotB hb1) (polyIte (polyNotB hb2) hp0 hp1) (polyIte (polyNotB hb2) hp2 hp3))
    (polyIte (polyNotB hb1) (polyIte (polyNotB hb2) hp4 hp5) hp6)

private theorem length_pack14_le (s : List Bool) :
    2 * (frameN 0 s).length + 2 * (frameN 1 s).length + 2 * (frameN 2 s).length +
      2 * (frameN 3 s).length + 2 * (frameN 4 s).length + 2 * (frameN 5 s).length +
      2 * (frameN 6 s).length + 2 * (frameN 7 s).length + 2 * (frameN 8 s).length +
      2 * (frameN 9 s).length + 2 * (frameN 10 s).length + 2 * (frameN 11 s).length +
      2 * (frameN 12 s).length + (afterN 13 s).length ≤ s.length := by
  have l0 : 2 * (frameN 0 s).length + (afterN 1 s).length ≤ s.length := length_frameN_afterN 0 s
  have l1 : 2 * (frameN 1 s).length + (afterN 2 s).length ≤ (afterN 1 s).length :=
    length_frameN_afterN 1 s
  have l2 : 2 * (frameN 2 s).length + (afterN 3 s).length ≤ (afterN 2 s).length :=
    length_frameN_afterN 2 s
  have l3 : 2 * (frameN 3 s).length + (afterN 4 s).length ≤ (afterN 3 s).length :=
    length_frameN_afterN 3 s
  have l4 : 2 * (frameN 4 s).length + (afterN 5 s).length ≤ (afterN 4 s).length :=
    length_frameN_afterN 4 s
  have l5 : 2 * (frameN 5 s).length + (afterN 6 s).length ≤ (afterN 5 s).length :=
    length_frameN_afterN 5 s
  have l6 : 2 * (frameN 6 s).length + (afterN 7 s).length ≤ (afterN 6 s).length :=
    length_frameN_afterN 6 s
  have l7 : 2 * (frameN 7 s).length + (afterN 8 s).length ≤ (afterN 7 s).length :=
    length_frameN_afterN 7 s
  have l8 : 2 * (frameN 8 s).length + (afterN 9 s).length ≤ (afterN 8 s).length :=
    length_frameN_afterN 8 s
  have l9 : 2 * (frameN 9 s).length + (afterN 10 s).length ≤ (afterN 9 s).length :=
    length_frameN_afterN 9 s
  have l10 : 2 * (frameN 10 s).length + (afterN 11 s).length ≤ (afterN 10 s).length :=
    length_frameN_afterN 10 s
  have l11 : 2 * (frameN 11 s).length + (afterN 12 s).length ≤ (afterN 11 s).length :=
    length_frameN_afterN 11 s
  have l12 : 2 * (frameN 12 s).length + (afterN 13 s).length ≤ (afterN 12 s).length :=
    length_frameN_afterN 12 s
  omega

private theorem length_pack14 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (pack14 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length =
      2 * a0.length + 2 * a1.length + 2 * a2.length + 2 * a3.length +
      2 * a4.length + 2 * a5.length + 2 * a6.length + 2 * a7.length +
      2 * a8.length + 2 * a9.length + 2 * a10.length + 2 * a11.length +
      2 * a12.length + a13.length + 13 := by
  simp only [pack14, List.length_append, length_delimit]
  omega

private theorem length_stepPh0 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 s : List Bool)
    (hsum : 2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length ≤ s.length) :
    (stepPh0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 s).length ≤ s.length + 30 := by
  unfold stepPh0
  split_ifs
  · linarith
  · rw [length_pack14]; simp only [show ph1.length = 3 from rfl, List.length_nil]; linarith
  · rw [length_pack14]; simp only [show ph6.length = 3 from rfl]; linarith

private theorem length_stepPh1 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  have hi7 := length_incBits a7
  unfold stepPh1
  split_ifs
  · rw [length_pack14]
    simp only [show ph1.length = 3 from rfl, List.length_tail, List.length_cons]
    omega
  · rw [length_pack14]; simp only [show ph2.length = 3 from rfl, List.length_nil]; omega

private theorem length_stepPh2 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  unfold stepPh2
  split_ifs
  · rw [length_pack14]
    simp only [show ph2.length = 3 from rfl, List.length_append, List.length_cons,
      List.length_nil, List.length_tail]
    omega
  · rw [length_pack14]
    simp only [show ph3.length = 3 from rfl, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem length_stepPh3 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh3 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  unfold stepPh3
  split_ifs
  · rw [length_pack14]
    simp only [show ph3.length = 3 from rfl, List.length_append, List.length_cons,
      List.length_nil, List.length_tail]
    omega
  · rw [length_pack14]
    simp only [show ph4.length = 3 from rfl, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem length_stepPh4 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  unfold stepPh4
  split_ifs
  · rw [length_pack14]
    simp only [show ph4.length = 3 from rfl, List.length_append, List.length_cons,
      List.length_nil, List.length_tail]
    omega
  · rw [length_pack14]
    simp only [show ph5.length = 3 from rfl, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem length_stepPh5 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh5 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  have hi10 := length_incBits a10
  unfold stepPh5
  split_ifs
  · rw [length_pack14]
    simp only [show ph5.length = 3 from rfl, List.length_append, List.length_cons,
      List.length_nil, List.length_tail]
    omega
  · rw [length_pack14]
    simp only [show ph6.length = 3 from rfl, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem length_stepPh6 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : List Bool) :
    (stepPh6 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).length ≤
      2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length + 30 := by
  have hi9 := length_incBits a9
  unfold stepPh6
  split_ifs
  · rw [length_pack14]
    simp only [show ph0.length = 3 from rfl, List.length_append, List.length_nil, List.length_tail]
    omega
  · rw [length_pack14]
    simp only [show ph0.length = 3 from rfl, List.length_cons, List.length_tail]
    omega

private theorem length_incStepBody (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 s : List Bool)
    (hsum : 2 * a0.length + 2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length +
      2 * a5.length + 2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length +
      2 * a10.length + 2 * a11.length + 2 * a12.length + a13.length ≤ s.length) :
    (incStepBody a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 s).length ≤ s.length + 30 := by
  have hsub : 2 * a1.length + 2 * a2.length + 2 * a3.length + 2 * a4.length + 2 * a5.length +
      2 * a6.length + 2 * a7.length + 2 * a8.length + 2 * a9.length + 2 * a10.length +
      2 * a11.length + 2 * a12.length + a13.length ≤ s.length := by omega
  unfold incStepBody
  cases a0.headD false <;> cases a0.tail.headD false <;> cases a0.tail.tail.headD false
  · exact length_stepPh0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 s hsub
  · exact (length_stepPh1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh2 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh3 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh5 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh6 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)
  · exact (length_stepPh6 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13).trans
      (Nat.add_le_add_right hsub 30)

private theorem length_incStepM (s : List Bool) : (incStepM s).length ≤ s.length + 30 :=
  length_incStepBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ s (length_pack14_le s)

private theorem incStepM_ph1 (bs rL rD jD pad acc : List Bool) (jU jS : List Bool)
    (a : ℕ) (iL iR wL wR : List Bool) :
    incStepM^[jU.length + 1]
      (pack14 ph1 bs rL rD jU jD jS (encodeNat a) iL iR wL wR pad acc) =
      pack14 ph2 bs rL rD (List.replicate jU.length true ++ jS) jD []
        (encodeNat (a + jU.length)) iL iR wL wR pad acc := by
  induction jU generalizing jS a with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp [incStepM, incStepBody, stepPh1, pack14, ph1, ph2, frameN, afterN]
  | cons u jU ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : incStepM (pack14 ph1 bs rL rD (u :: jU) jD jS (encodeNat a) iL iR wL wR pad acc) =
        pack14 ph1 bs rL rD jU jD (true :: jS) (encodeNat (a + 1)) iL iR wL wR pad acc := by
      simp [incStepM, incStepBody, stepPh1, pack14, ph1, frameN, afterN, incBits_encodeNat]
    rw [hs, ih (true :: jS) (a + 1)]
    have hrep : List.replicate jU.length true ++ true :: jS =
        List.replicate (jU.length + 1) true ++ jS := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hrep, show a + 1 + jU.length = a + (jU.length + 1) by omega]

private theorem incStepM_ph2 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) :
    incStepM^[iR.length + 1]
      (pack14 ph2 bs rL rD jU jD jS jB iL iR wL wR pad acc) =
      pack14 ph3 bs rL rD jU jD jS jB [] (iL ++ iR) wL wR pad
        (acc ++ quadBits iR ++ [true, false]) := by
  induction iR generalizing iL acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp [incStepM, incStepBody, stepPh2, pack14, ph2, ph3, frameN, afterN, quadBits]
  | cons c iR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : incStepM (pack14 ph2 bs rL rD jU jD jS jB iL (c :: iR) wL wR pad acc) =
        pack14 ph2 bs rL rD jU jD jS jB (iL ++ [c]) iR wL wR pad
          (acc ++ [true, true, true, c]) := by
      simp [incStepM, incStepBody, stepPh2, pack14, ph2, frameN, afterN]
    rw [hs, ih (iL ++ [c]) (acc ++ [true, true, true, c])]
    simp [quadBits, List.append_assoc]

private theorem incStepM_ph3 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) :
    incStepM^[wR.length + 1]
      (pack14 ph3 bs rL rD jU jD jS jB iL iR wL wR pad acc) =
      pack14 ph4 bs rL rD jU jD jS jB iL iR [] (wL ++ wR) pad
        (acc ++ quadBits wR ++ [true, false, true, true, false]) := by
  induction wR generalizing wL acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp [incStepM, incStepBody, stepPh3, pack14, ph3, ph4, frameN, afterN, quadBits]
  | cons c wR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : incStepM (pack14 ph3 bs rL rD jU jD jS jB iL iR wL (c :: wR) pad acc) =
        pack14 ph3 bs rL rD jU jD jS jB iL iR (wL ++ [c]) wR pad
          (acc ++ [true, true, true, c]) := by
      simp [incStepM, incStepBody, stepPh3, pack14, ph3, frameN, afterN]
    rw [hs, ih (wL ++ [c]) (acc ++ [true, true, true, c])]
    simp [quadBits, List.append_assoc]

private theorem incStepM_ph4 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) :
    incStepM^[jB.length + 1]
      (pack14 ph4 bs rL rD jU jD jS jB iL iR wL wR pad acc) =
      pack14 ph5 bs rL rD jU jD jS [] iL iR wL wR pad
        (acc ++ quadBits jB ++ [true, false]) := by
  induction jB generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp [incStepM, incStepBody, stepPh4, pack14, ph4, ph5, frameN, afterN, quadBits]
  | cons c jB ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : incStepM (pack14 ph4 bs rL rD jU jD jS (c :: jB) iL iR wL wR pad acc) =
        pack14 ph4 bs rL rD jU jD jS jB iL iR wL wR pad
          (acc ++ [true, true, true, c]) := by
      simp [incStepM, incStepBody, stepPh4, pack14, ph4, frameN, afterN]
    rw [hs, ih (acc ++ [true, true, true, c])]
    simp [quadBits, List.append_assoc]

private theorem incStepM_ph5 (bs rL rD jU jD jS jB iL iR wL wR pad acc : List Bool) :
    incStepM^[wR.length + 1]
      (pack14 ph5 bs rL rD jU jD jS jB iL iR wL wR pad acc) =
      pack14 ph6 bs rL rD jU jD jS jB iL iR [] (incBits (wL ++ wR)) pad
        (acc ++ quadBits wR ++ [true, false, true, true, false]) := by
  induction wR generalizing wL acc with
  | nil =>
    rw [List.length_nil, Nat.zero_add, Function.iterate_one]
    simp [incStepM, incStepBody, stepPh5, pack14, ph5, ph6, frameN, afterN, quadBits]
  | cons c wR ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : incStepM (pack14 ph5 bs rL rD jU jD jS jB iL iR wL (c :: wR) pad acc) =
        pack14 ph5 bs rL rD jU jD jS jB iL iR (wL ++ [c]) wR pad
          (acc ++ [true, true, true, c]) := by
      simp [incStepM, incStepBody, stepPh5, pack14, ph5, frameN, afterN]
    rw [hs, ih (wL ++ [c]) (acc ++ [true, true, true, c])]
    simp [quadBits, List.append_assoc]

private theorem incStepM_pair (n i j w d r : ℕ) (hi : i < n) (hd : 1 ≤ d) (hr : j + 1 + r = n)
    (b : Bool) (bs pad acc : List Bool) :
    ∃ s ≤ 5 * n + 2 * w + 8,
      incStepM^[s] (pack14 ph0 (b :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w) pad acc) =
      let w' := if b then w + 1 else w
      let acc' := if b then
        acc ++ delimit (bitEncode (i + 1, w, 1)) ++ delimit (bitEncode (j + 1, w, 1))
        else acc
      if d = 1 then
        pack14 ph0 bs (List.replicate r true) [] (List.replicate n true) [] [] [] []
          (encodeNat (i + 2)) [] (encodeNat w') pad acc'
      else
        pack14 ph0 bs (List.replicate (d - 1) true) (List.replicate (r + 1) true)
          (List.replicate j true) (List.replicate (r + 1) true) [] [] []
          (encodeNat (i + 1)) [] (encodeNat w') pad acc' := by
  have hph6 (w' : ℕ) (acc' : List Bool) :
      incStepM (pack14 ph6 (b :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w') pad acc') =
      if d = 1 then
        pack14 ph0 bs (List.replicate r true) [] (List.replicate n true) [] [] [] []
          (encodeNat (i + 2)) [] (encodeNat w') pad acc'
      else
        pack14 ph0 bs (List.replicate (d - 1) true) (List.replicate (r + 1) true)
          (List.replicate j true) (List.replicate (r + 1) true) [] [] []
          (encodeNat (i + 1)) [] (encodeNat w') pad acc' := by
    cases d with
    | zero => omega
    | succ d0 =>
      cases d0 with
      | zero =>
        simp only [incStepM, incStepBody, stepPh6, pack14, ph6, ph0, frameN, afterN,
          firstFrame_delimit, afterFrame_delimit, List.replicate_succ, List.replicate_zero,
          List.tail_cons, List.isEmpty_nil, List.headD_cons, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, incBits_encodeNat]
        have hrep : List.replicate r true ++ true :: List.replicate j true =
            List.replicate n true := by
          rw [← List.replicate_succ, ← List.replicate_add, show r + (j + 1) = n by omega]
        rw [hrep]
      | succ d1 =>
        simp only [incStepM, incStepBody, stepPh6, pack14, ph6, ph0, frameN, afterN,
          firstFrame_delimit, afterFrame_delimit, List.replicate_succ, List.tail_cons,
          List.isEmpty_cons, List.headD_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_one_sub_one]
        simp
  cases b with
  | false =>
    refine ⟨2, by omega, ?_⟩
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply, Function.iterate_one]
    have hs0 : incStepM (pack14 ph0 (false :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w) pad acc) =
        pack14 ph6 (false :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w) pad acc := by
      simp [incStepM, incStepBody, stepPh0, pack14, ph0, ph6, frameN, afterN]
    rw [hs0, hph6 w acc]
    simp
  | true =>
    have hs0 : incStepM (pack14 ph0 (true :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w) pad acc) =
        pack14 ph1 (true :: bs) (List.replicate d true) (List.replicate r true)
        (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat 0) []
        (encodeNat (i + 1)) [] (encodeNat w) pad acc := by
      simp [incStepM, incStepBody, stepPh0, pack14, ph0, ph1, frameN, afterN]; rfl
    have s1 := incStepM_ph1 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate r true) pad acc (List.replicate (j + 1) true) [] 0 []
      (encodeNat (i + 1)) [] (encodeNat w)
    simp only [List.length_replicate, List.append_nil, Nat.zero_add] at s1
    have s2 := incStepM_ph2 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
      (encodeNat (i + 1)) [] (encodeNat w) pad acc
    simp only [List.nil_append] at s2
    have s3 := incStepM_ph3 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
      (encodeNat (i + 1)) [] (encodeNat w) pad
      (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false])
    simp only [List.nil_append] at s3
    have s4 := incStepM_ph4 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
      (encodeNat (i + 1)) [] (encodeNat w) pad
      (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false] ++ quadBits (encodeNat w) ++
        [true, false, true, true, false])
    have s5 := incStepM_ph5 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate (j + 1) true) (List.replicate r true) [] [] []
      (encodeNat (i + 1)) [] (encodeNat w) pad
      (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false] ++ quadBits (encodeNat w) ++
        [true, false, true, true, false] ++ quadBits (encodeNat (j + 1)) ++ [true, false])
    simp only [List.nil_append, incBits_encodeNat] at s5
    have hacc_eq : acc ++ quadBits (encodeNat (i + 1)) ++ [true, false] ++
        quadBits (encodeNat w) ++ [true, false, true, true, false] ++
        quadBits (encodeNat (j + 1)) ++ [true, false] ++ quadBits (encodeNat w) ++
        [true, false, true, true, false] =
        acc ++ delimit (bitEncode (i + 1, w, 1)) ++ delimit (bitEncode (j + 1, w, 1)) := by
      rw [delimit_bitEncode_edge, delimit_bitEncode_edge]
      simp [List.append_assoc]
    rw [hacc_eq] at s5
    let S := 1 + (((encodeNat w).length + 1) + (((encodeNat (j + 1)).length + 1) +
      (((encodeNat w).length + 1) + (((encodeNat (i + 1)).length + 1) + ((j + 1 + 1) + 1)))))
    have hlen_i : (encodeNat (i + 1)).length ≤ n := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    have hlen_j : (encodeNat (j + 1)).length ≤ n := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
    have hlen_w : (encodeNat w).length ≤ w := by
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    have hS : S ≤ 5 * n + 2 * w + 8 := by dsimp [S]; omega
    let x0 := pack14 ph0 (true :: bs) (List.replicate d true) (List.replicate r true)
      (List.replicate (j + 1) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
      [] (encodeNat w) pad acc
    have hrun0 : incStepM^[1] x0 =
        pack14 ph1 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat 0) []
          (encodeNat (i + 1)) [] (encodeNat w) pad acc := by
      rw [Function.iterate_one]; exact hs0
    have hrun1 : incStepM^[(j + 1 + 1) + 1] x0 =
        pack14 ph2 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
          (encodeNat (i + 1)) [] (encodeNat w) pad acc := by
      rw [Function.iterate_add_apply, hrun0]; exact s1
    have hrun2 : incStepM^[((encodeNat (i + 1)).length + 1) + ((j + 1 + 1) + 1)] x0 =
        pack14 ph3 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
          (encodeNat (i + 1)) [] (encodeNat w) pad
          (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false]) := by
      rw [Function.iterate_add_apply, hrun1]; exact s2
    have hrun3 : incStepM^[((encodeNat w).length + 1) +
        (((encodeNat (i + 1)).length + 1) + ((j + 1 + 1) + 1))] x0 =
        pack14 ph4 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] (encodeNat (j + 1)) []
          (encodeNat (i + 1)) [] (encodeNat w) pad
          (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false] ++ quadBits (encodeNat w) ++
            [true, false, true, true, false]) := by
      rw [Function.iterate_add_apply, hrun2]; exact s3
    have hrun4 : incStepM^[((encodeNat (j + 1)).length + 1) + (((encodeNat w).length + 1) +
        (((encodeNat (i + 1)).length + 1) + ((j + 1 + 1) + 1)))] x0 =
        pack14 ph5 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] [] []
          (encodeNat (i + 1)) [] (encodeNat w) pad
          (acc ++ quadBits (encodeNat (i + 1)) ++ [true, false] ++ quadBits (encodeNat w) ++
            [true, false, true, true, false] ++ quadBits (encodeNat (j + 1)) ++ [true, false]) := by
      rw [Function.iterate_add_apply, hrun3]; exact s4
    have hrun5 : incStepM^[((encodeNat w).length + 1) + (((encodeNat (j + 1)).length + 1) +
        (((encodeNat w).length + 1) + (((encodeNat (i + 1)).length + 1) + ((j + 1 + 1) + 1))))]
        x0 =
        pack14 ph6 (true :: bs) (List.replicate d true) (List.replicate r true)
          (List.replicate (j + 1) true) (List.replicate r true) [] [] []
          (encodeNat (i + 1)) [] (encodeNat (w + 1)) pad
          (acc ++ delimit (bitEncode (i + 1, w, 1)) ++ delimit (bitEncode (j + 1, w, 1))) := by
      rw [Function.iterate_add_apply, hrun4]; exact s5
    refine ⟨S, hS, ?_⟩
    change incStepM^[S] x0 = _
    dsimp only [S]
    rw [Function.iterate_add_apply, hrun5, Function.iterate_one]
    exact hph6 (w + 1) _

private def rowPairsFrom (i j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 => (i, j) :: rowPairsFrom i (j - 1) d

private theorem rowPairsFrom_length (i j d : ℕ) : (rowPairsFrom i j d).length = d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp [rowPairsFrom, ih]

private theorem filter_range_reverse_eq (i m : ℕ) (him : i ≤ m) :
    ((List.range (m + 1)).reverse.filter (i < ·)).map (i, ·) =
      rowPairsFrom i m (m - i) := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [rowPairsFrom]
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons]
    by_cases hlt : i < m + 1
    · simp only [hlt, decide_true]
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, rowPairsFrom, Nat.add_sub_cancel]
      exact congrArg ((i, m + 1) :: ·) (ih (by omega))
    · have heq : i = m + 1 := by omega
      subst heq
      have hnil : ((List.range (m + 1)).reverse.filter (m + 1 < ·)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_reverse, List.mem_range] at hx
        simp [Nat.not_lt.mpr (by omega : x ≤ m + 1)]
      simp [hnil, rowPairsFrom]

private theorem pairs_row_eq (n i : ℕ) (hi : i < n) :
    ((List.range n).reverse.filter (i < ·)).map (i, ·) =
      rowPairsFrom i (n - 1) (n - 1 - i) := by
  cases n with
  | zero => omega
  | succ m => exact filter_range_reverse_eq i m (by omega)

private theorem incStepM_row (n i w d r : ℕ) (hi : i + 1 < n) (hd : 1 ≤ d)
    (hdr : d + r = n - 1 - i) (bs rest pad acc : List Bool) (hbs : bs.length = d) :
    ∃ s ≤ d * (5 * n + 2 * (w + d) + 8),
      incStepM^[s] (pack14 ph0 (bs ++ rest) (List.replicate d true) (List.replicate r true)
        (List.replicate (n - r) true) (List.replicate r true) [] [] [] (encodeNat (i + 1))
        [] (encodeNat w) pad acc) =
      pack14 ph0 rest (List.replicate (n - 2 - i) true) [] (List.replicate n true) [] [] [] []
        (encodeNat (i + 2)) [] (encodeNat (w + (bs.filter id).length)) pad
        (acc ++ bitEncode (incEdgesAux w ((rowPairsFrom i (n - 1 - r) d).zip bs))) := by
  induction d generalizing w r bs acc with
  | zero => omega
  | succ d0 ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at hbs
    have hbs' : bs.length = d0 := by simpa using hbs
    have hj : n - 1 - r + 1 = n - r := by omega
    have hrn : n - 1 - r + 1 + r = n := by omega
    obtain ⟨s1, hs1, hrun1⟩ := incStepM_pair n i (n - 1 - r) w (d0 + 1) r (by omega) (by omega) hrn
      b (bs ++ rest) pad acc
    rw [hj] at hrun1
    cases d0 with
    | zero =>
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hbs'
      have hre : r = n - 2 - i := by omega
      subst hre
      simp only [↓reduceIte] at hrun1
      refine ⟨s1, by nlinarith, ?_⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
        simpa only [List.cons_append, List.nil_append, List.filter_cons, id_eq, List.filter_nil,
          List.length_nil, Nat.add_zero, rowPairsFrom, List.zip_cons_cons, List.zip_nil_right,
          incEdgesAux] using by
          simpa [show bitEncode ([] : List (ℕ × ℕ × ℕ)) = [] from rfl] using hrun1
      | true =>
        simp only [↓reduceIte, List.nil_append] at hrun1
        simp only [List.cons_append, List.nil_append, List.filter_cons, id_eq, List.filter_nil,
          rowPairsFrom, List.zip_cons_cons, List.zip_nil_right, incEdgesAux]
        have henc : bitEncode [(i + 1, w, 1), (n - 1 - (n - 2 - i) + 1, w, 1)] =
            delimit (bitEncode (i + 1, w, 1)) ++
              delimit (bitEncode (n - 1 - (n - 2 - i) + 1, w, 1)) := by
          change delimit (bitEncode (i + 1, w, 1)) ++
            (delimit (bitEncode (n - 1 - (n - 2 - i) + 1, w, 1)) ++ []) = _
          simp
        rw [henc, ← List.append_assoc, hj]
        simpa only [↓reduceIte, List.length_singleton] using hrun1
    | succ d1 =>
      have hne : d1 + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte, Nat.add_one_sub_one] at hrun1
      let w' := if b then w + 1 else w
      let acc' := if b then
        acc ++ delimit (bitEncode (i + 1, w, 1)) ++ delimit (bitEncode (n - r, w, 1))
        else acc
      have hnr : n - (r + 1) = n - 1 - r := by omega
      obtain ⟨s2, hs2, hrun2⟩ := ih w' (r + 1) (by omega) (by omega) bs acc' hbs'
      rw [hnr] at hrun2
      refine ⟨s2 + s1, ?_, ?_⟩
      · have hw' : w' ≤ w + 1 := by dsimp [w']; split_ifs <;> omega
        nlinarith
      · rw [List.cons_append, Function.iterate_add_apply, hrun1]
        change incStepM^[s2] (pack14 ph0 (bs ++ rest) (List.replicate (d1 + 1) true)
          (List.replicate (r + 1) true) (List.replicate (n - 1 - r) true)
          (List.replicate (r + 1) true) [] [] [] (encodeNat (i + 1)) [] (encodeNat w') pad acc') = _
        rw [hrun2]
        have hstep_sub : n - 1 - r - 1 = n - 1 - (r + 1) := by omega
        have hrow_unfold : rowPairsFrom i (n - 1 - r) (d1 + 1 + 1) =
            (i, n - 1 - r) :: rowPairsFrom i (n - 1 - (r + 1)) (d1 + 1) := by
          rw [rowPairsFrom, hstep_sub]
        cases b with
        | false =>
          rw [hrow_unfold]
          simp only [w', acc', Bool.false_eq_true, ↓reduceIte, List.filter_cons, id_eq,
            List.zip_cons_cons, incEdgesAux]
        | true =>
          rw [hrow_unfold]
          simp only [w', acc', ↓reduceIte, List.filter_cons, id_eq, List.length_cons,
            List.zip_cons_cons, incEdgesAux]
          have henc : bitEncode ((i + 1, w, 1) :: (n - 1 - r + 1, w, 1) ::
              incEdgesAux (w + 1) ((rowPairsFrom i (n - 1 - (r + 1)) (d1 + 1)).zip bs)) =
              delimit (bitEncode (i + 1, w, 1)) ++ delimit (bitEncode (n - 1 - r + 1, w, 1)) ++
                bitEncode (incEdgesAux (w + 1)
                  ((rowPairsFrom i (n - 1 - (r + 1)) (d1 + 1)).zip bs)) := by
            change delimit (bitEncode (i + 1, w, 1)) ++
              (delimit (bitEncode (n - 1 - r + 1, w, 1)) ++ _) = _
            exact (List.append_assoc _ _ _).symm
          rw [henc, hj,
            show w + 1 + (bs.filter id).length = w + ((bs.filter id).length + 1) by omega]
          simp only [List.append_assoc]

private theorem incStepM_rows (n : ℕ) (hn : 2 ≤ n) (i w : ℕ) (hi : i ≤ n - 1)
    (bs pad acc : List Bool)
    (hbs : bs.length = ((List.range' i (n - 1 - i)).flatMap fun a =>
      ((List.range n).reverse.filter (a < ·)).map (a, ·)).length) :
    ∃ s ≤ bs.length * (5 * n + 2 * (w + bs.length) + 8),
      incStepM^[s] (pack14 ph0 bs (List.replicate (n - 1 - i) true) [] (List.replicate n true) []
        [] [] [] (encodeNat (i + 1)) [] (encodeNat w) pad acc) =
      pack14 ph0 [] [] [] (List.replicate n true) [] [] [] [] (encodeNat n) []
        (encodeNat (w + (bs.filter id).length)) pad
        (acc ++ bitEncode (incEdgesAux w (((List.range' i (n - 1 - i)).flatMap fun a =>
          ((List.range n).reverse.filter (a < ·)).map (a, ·)).zip bs))) := by
  generalize hk : n - 1 - i = k at hbs ⊢
  induction k generalizing i w bs acc with
  | zero =>
    have hieq : i = n - 1 := by omega
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [Function.iterate_zero, id_eq, List.replicate_zero, List.filter_nil, List.length_nil,
      Nat.add_zero, List.range'_zero, List.flatMap_nil, List.zip_nil_left, incEdgesAux, hieq,
      show n - 1 + 1 = n by omega]
    change _ = pack14 _ _ _ _ _ _ _ _ _ _ _ _ _ (acc ++ [])
    simp
  | succ k ih =>
    have hilt : i + 1 < n := by omega
    rw [List.range'_succ, List.flatMap_cons] at hbs ⊢
    rw [pairs_row_eq n i (by omega)] at hbs ⊢
    have hrow_len : (rowPairsFrom i (n - 1) (n - 1 - i)).length = n - 1 - i :=
      rowPairsFrom_length i (n - 1) (n - 1 - i)
    rw [List.length_append, hrow_len] at hbs
    let b1 := bs.take (n - 1 - i)
    let b2 := bs.drop (n - 1 - i)
    have hb1 : b1.length = n - 1 - i := by
      simp [b1, Nat.min_eq_left (by omega : n - 1 - i ≤ bs.length)]
    have hb2 : b2.length = ((List.range' (i + 1) k).flatMap fun a =>
        ((List.range n).reverse.filter (a < ·)).map (a, ·)).length := by
      simp [b2, hbs]
    have hsplit : b1 ++ b2 = bs := List.take_append_drop _ _
    obtain ⟨s1, hs1, hrun1⟩ := incStepM_row n i w (n - 1 - i) 0 hilt (by omega) (by omega)
      b1 b2 pad acc hb1
    rw [Nat.sub_zero, hsplit] at hrun1
    have hsub1 : n - 2 - i = k := by omega
    have hk' : n - 1 - (i + 1) = k := by omega
    simp only [hsub1, hk, List.replicate_zero] at hrun1
    obtain ⟨s2, hs2, hrun2⟩ := ih (i + 1) (w + (b1.filter id).length) (by omega) b2
      (acc ++ bitEncode (incEdgesAux w ((rowPairsFrom i (n - 1) (k + 1)).zip b1)))
      hk' hb2
    refine ⟨s2 + s1, ?_, ?_⟩
    · have hb1_filt : (b1.filter id).length ≤ b1.length := List.length_filter_le id b1
      have hlen_sum : b1.length + b2.length = bs.length := by rw [← List.length_append, hsplit]
      nlinarith
    · rw [Function.iterate_add_apply, hrun1]
      change incStepM^[s2] (pack14 ph0 b2 (List.replicate k true) [] (List.replicate n true) [] []
        [] [] (encodeNat (i + 1 + 1)) [] (encodeNat (w + (b1.filter id).length)) pad
        (acc ++ bitEncode (incEdgesAux w ((rowPairsFrom i (n - 1) (k + 1)).zip b1)))) = _
      rw [hrun2, ← hk]
      have hzip : ((rowPairsFrom i (n - 1) (n - 1 - i)) ++
          ((List.range' (i + 1) k).flatMap fun a =>
            ((List.range n).reverse.filter (a < ·)).map (a, ·))).zip bs =
          (rowPairsFrom i (n - 1) (n - 1 - i)).zip b1 ++
          ((List.range' (i + 1) k).flatMap fun a =>
            ((List.range n).reverse.filter (a < ·)).map (a, ·)).zip b2 := by
        rw [← hsplit, List.zip_append (by rw [hrow_len, hb1])]
      have haux_app : ∀ (w0 : ℕ) (ps qs : List ((ℕ × ℕ) × Bool)),
          incEdgesAux w0 (ps ++ qs) =
            incEdgesAux w0 ps ++ incEdgesAux (w0 + (ps.filter (·.2)).length) qs := by
        intro w0 ps qs
        induction ps generalizing w0 with
        | nil => simp [incEdgesAux]
        | cons p ps ihp =>
          rcases p with ⟨⟨u, v⟩, c⟩
          cases c
          · simp [incEdgesAux, ihp]
          · simp [incEdgesAux, ihp, Nat.add_assoc, Nat.add_comm]
      have hfilt_zip : ∀ (ps : List (ℕ × ℕ)) (cs : List Bool), ps.length = cs.length →
          ((ps.zip cs).filter (·.2)).length = (cs.filter id).length := by
        intro ps
        induction ps with
        | nil =>
          intro cs hcs
          obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs.symm)
          rfl
        | cons p ps ihp =>
          intro cs hcs
          rcases cs with _ | ⟨c, cs⟩
          · simp at hcs
          · have := ihp cs (by simpa using hcs)
            cases c <;> simp [this]
      rw [hzip, haux_app, hfilt_zip _ _ (by rw [hrow_len, hb1])]
      have hfb : (bs.filter id).length = (b1.filter id).length + (b2.filter id).length := by
        rw [← hsplit, List.filter_append, List.length_append]
      rw [hfb, Nat.add_assoc]
      simp only [bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]

private def incInit (x : List Bool) : List Bool :=
  pack14 ph0 (getBits x) (getN x).tail [] (getN x) [] [] [] [] [true] []
    (incBits (unaryToBin (getN x))) (padSq 4 x) []

private theorem polyIncInit : IsPolyTime incInit :=
  polyPack14 (polyConst ph0) polyGetBits (polyGetN.comp polyTail) (polyConst []) polyGetN
    (polyConst []) (polyConst []) (polyConst []) (polyConst []) (polyConst [true]) (polyConst [])
    ((polyGetN.comp polyUnaryToBin).comp polyIncBits) (polyPadSq 4) (polyConst [])

private def incIter (b : List Bool) : List Bool :=
  incStepM^[(bitEncode b).length + 1] b

private theorem polyIncIter : IsPolyTime incIter :=
  IsPolyTime.iterate polyIncStepM 90 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_incStepM t
    omega)

private def emitInc : List Bool → List Bool :=
  afterN 13 ∘ incIter ∘ incInit

private theorem polyEmitInc : IsPolyTime emitInc :=
  (polyIncInit.comp polyIncIter).comp (polyAfterN 13)

private theorem emitInc_encodeKG (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) :
    emitInc (encodeKG k n bits) = bitEncode (incEdges n bits) := by
  set x := encodeKG k n bits
  have hxlen : x.length = k + n + bits.length + 2 := by
    simp [x, encodeKG]; omega
  have hinit_eq : incInit x = pack14 ph0 bits (List.replicate n true).tail []
      (List.replicate n true) [] [] [] [] (encodeNat 1) [] (encodeNat (n + 1)) (padSq 4 x) [] := by
    unfold incInit
    rw [getBits_encodeKG, getN_encodeKG, unaryToBin_eq, List.length_replicate, incBits_encodeNat]
    rfl
  unfold emitInc incIter
  simp only [Function.comp_apply]
  rw [hinit_eq]
  by_cases hn2 : 2 ≤ n
  · have hpairs_eq : pairs n = (List.range' 0 (n - 1)).flatMap fun a =>
        ((List.range n).reverse.filter (a < ·)).map (a, ·) := by
      unfold pairs
      have hrg1 : List.range n = List.range (n - 1) ++ [n - 1] := by
        rw [← List.range_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      conv_lhs => arg 2; rw [hrg1]
      rw [List.flatMap_append, List.flatMap_singleton]
      have hlast : ((List.range n).reverse.filter (n - 1 < ·)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [List.mem_reverse, List.mem_range] at hy
        simp [Nat.not_lt.mpr (by omega : y ≤ n - 1)]
      have hrg : List.range (n - 1) = List.range' 0 (n - 1) := by
        rw [List.range'_eq_map_range]; simp
      rw [hlast, List.map_nil, List.append_nil, hrg]
    have htail : (List.replicate n true).tail = List.replicate (n - 1) true := by
      cases n with | zero => omega | succ m => simp [List.replicate_succ]
    rw [htail]
    obtain ⟨s, hs, hrun⟩ := incStepM_rows n hn2 0 (n + 1) (by omega) bits
      (padSq 4 x) [] (by rw [Nat.sub_zero, ← hpairs_eq]; exact hlen)
    simp only [Nat.sub_zero, Nat.zero_add] at hrun
    set N := (bitEncode (pack14 ph0 bits (List.replicate (n - 1) true) []
        (List.replicate n true) [] [] [] [] (encodeNat 1) [] (encodeNat (n + 1))
        (padSq 4 x) [])).length + 1
    have htot : s ≤ N := by
      dsimp only [N]
      rw [length_bitEncode_bits]
      simp only [pack14, padSq, List.length_append, length_delimit, List.length_replicate]
      nlinarith
    have hfix : incStepM (pack14 ph0 [] [] [] (List.replicate n true) [] [] [] [] (encodeNat n) []
        (encodeNat (n + 1 + (bits.filter id).length)) (padSq 4 x)
        ([] ++ bitEncode (incEdgesAux (n + 1) (((List.range' 0 (n - 1)).flatMap fun a =>
          ((List.range n).reverse.filter (a < ·)).map (a, ·)).zip bits)))) =
        pack14 ph0 [] [] [] (List.replicate n true) [] [] [] [] (encodeNat n) []
        (encodeNat (n + 1 + (bits.filter id).length)) (padSq 4 x)
        ([] ++ bitEncode (incEdgesAux (n + 1) (((List.range' 0 (n - 1)).flatMap fun a =>
          ((List.range n).reverse.filter (a < ·)).map (a, ·)).zip bits))) := by
      simp [incStepM, incStepBody, stepPh0, pack14, ph0, frameN, afterN]
    rw [show N = (N - s) + s by omega, Function.iterate_add_apply, hrun,
      Function.iterate_fixed hfix, ← hpairs_eq]
    simp only [pack14, afterN, afterFrame_delimit, List.nil_append, incEdges]
  · have hpnil : pairs n = [] := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero (by simpa [hpnil] using hlen)
    have hfix : incStepM (pack14 ph0 [] (List.replicate n true).tail [] (List.replicate n true) []
        [] [] [] (encodeNat 1) [] (encodeNat (n + 1)) (padSq 4 x) []) =
        pack14 ph0 [] (List.replicate n true).tail [] (List.replicate n true) []
        [] [] [] (encodeNat 1) [] (encodeNat (n + 1)) (padSq 4 x) [] := by
      simp [incStepM, incStepBody, stepPh0, pack14, ph0, frameN, afterN]
    rw [Function.iterate_fixed hfix]
    simp only [pack14, afterN, afterFrame_delimit, incEdges, hpnil, List.zip_nil_left, incEdgesAux]
    rfl

/-! ### Assembling the reduction from SAT to STEINER TREE IN SPLIT GRAPHS -/

private def vcToSteiner (x : List Bool) : List Bool :=
  if !(getK x).isEmpty && (getN x).isEmpty then []
  else
    delimit (unaryToBin ([true] ++ getN x ++ getTrueBits x)) ++
      (delimit (emitClique x ++ emitInc x) ++
        (delimit (emitTerms x) ++ unaryToBin (getTrueBits x ++ getK x)))

private theorem polyVcToSteiner : IsPolyTime vcToSteiner := by
  have hcond : IsPolyTime fun x : List Bool => !(getK x).isEmpty && (getN x).isEmpty :=
    IsPolyTime.combine Bool.and (polyNotB (polyGetK.comp polyIsEmpty)) (polyGetN.comp polyIsEmpty)
  have hN : IsPolyTime fun x : List Bool => unaryToBin ([true] ++ getN x ++ getTrueBits x) :=
    (polyAppend (polyAppend (polyConst [true]) polyGetN) polyGetTrueBits).comp polyUnaryToBin
  have hE : IsPolyTime fun x : List Bool => emitClique x ++ emitInc x :=
    polyAppend polyEmitClique polyEmitInc
  have hK : IsPolyTime fun x : List Bool => unaryToBin (getTrueBits x ++ getK x) :=
    (polyAppend polyGetTrueBits polyGetK).comp polyUnaryToBin
  exact polyIte hcond (polyConst []) (polyPack hN (polyPack hE (polyPack polyEmitTerms hK)))

private theorem vcToSteiner_noKG : vcToSteiner noKG = [] := by
  simp [vcToSteiner, noKG, getK_encodeKG, getN_encodeKG]

private theorem vcToSteiner_encodeKG (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) (hkn : k ≤ n) :
    vcToSteiner (encodeKG k n bits) = bitEncode (vcInst k n bits) := by
  have hcond : (!((getK (encodeKG k n bits)).isEmpty) &&
      (getN (encodeKG k n bits)).isEmpty) = false := by
    rw [getK_encodeKG, getN_encodeKG]
    cases n with
    | zero =>
      obtain rfl : k = 0 := by omega
      rfl
    | succ n0 =>
      simp [List.replicate_succ]
  unfold vcToSteiner
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, getK_encodeKG, getN_encodeKG, getTrueBits_encodeKG,
    emitClique_encodeKG k n bits hlen, emitInc_encodeKG k n bits hlen, emitTerms_encodeKG,
    unaryToBin_eq, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  change _ = delimit (encodeNat (1 + n + (bits.filter id).length)) ++
    (delimit (bitEncode (cliqueEdges n ++ incEdges n bits)) ++
      (delimit (bitEncode (termList n (bits.filter id).length)) ++
        encodeNat ((bits.filter id).length + k)))
  simp only [bitEncode_eq_flatMap, List.flatMap_append, Nat.zero_add]

private theorem steinerDec_nil : steinerTreeSplitGraphsDec [] = false := rfl

private theorem vcToSteiner_correct_encodeKG (k n : ℕ) (bits : List Bool)
    (hlen : bits.length = (pairs n).length) (hkn : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      steinerTreeSplitGraphsDec (vcToSteiner (encodeKG k n bits)) := by
  classical
  rw [Bool.eq_iff_iff, vcToSteiner_encodeKG k n bits hlen hkn, vertexCoverDec,
    kgDec_encodeKG_eq_true, steinerTreeSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [hlen, true_and, vcInst_wellFormed hlen]
  exact vcInst_feasible_iff hlen hkn

/-- **SAT reduces to STEINER TREE IN SPLIT GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: White, Farber and Pulleyblank (1985). -/
public theorem satDec_polyManyOneRed_steinerTreeSplitGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeSplitGraphsDec := by
  refine ⟨vcToSteiner ∘ isToVc ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp polyVcToSteiner)),
    ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique x, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  simp only [Function.comp_apply]
  unfold reduceClique
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    have hno : isToVc (flipKG noKG) = noKG := by
      simp [flipKG, isToVc, noKG]
    rw [hno, vcToSteiner_noKG, vertexCoverDec_noKG, steinerDec_nil]
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG, isToVc]
    split_ifs with hkn
    · exact vcToSteiner_correct_encodeKG ((occs φ).length - φ.length) (occs φ).length
        ((cliqueBits φ).map not) (by simp [cliqueBits]) (Nat.sub_le _ _)
    · rw [vcToSteiner_noKG, vertexCoverDec_noKG, steinerDec_nil]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
