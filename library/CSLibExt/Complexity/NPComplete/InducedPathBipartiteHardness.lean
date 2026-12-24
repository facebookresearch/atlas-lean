/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedPathBipartiteDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to INDUCED PATH for bipartite graphs

This module proves that SAT has a polynomial-time many-one reduction to INDUCED PATH for
bipartite graphs (`satDec_polyManyOneRed_inducedPathBipartite`).

The reduction and proof are derived here.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* (problem GT23, INDUCED PATH, comment on bipartite graphs)][garey1979computers]
  (not read; unverified)
* [M. Yannakakis, *Node- and Edge-Deletion NP-Complete Problems* (STOC 1978,
  pp. 253-264)][yannakakis1978node] (not read; unverified)
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.NPComplete.InducedPath (InducedPathInstance InducedPathFeasible)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible
    hamiltonianPathUndirectedDec satDec_polyManyOneRed_hamiltonianPathUndirected)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (marksStep frameMarks frameMarks_frames)
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan polyAppend polyDelimit polyPair)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The 1-subdivision construction -/

private abbrev Edges := List (ℕ × ℕ)

private def subdivPair (n j : ℕ) (e : ℕ × ℕ) : Edges :=
  [(e.1, n + j), (e.2, n + j)]

private def subdivEdges (n : ℕ) (E : Edges) : Edges :=
  (List.range E.length).flatMap fun j => subdivPair n j (E.getD j (0, 0))

-- Given `(n, E)` with `n > 0`, vertices `0, ..., n - 1` are the original vertices, `n + j`
-- (`0 ≤ j < |E|`) subdivides `E[j]`, and the remaining `n` vertices are isolated so that
-- `0 < 2 * n - 1 ≤ 2 * n + |E|` holds even when `|E| < n - 1`.
private def subdivInst (i : HamiltonianPathUndirectedInstance) : InducedPathInstance :=
  (i.1 + i.1 + i.2.length, subdivEdges i.1 i.2, i.1 + i.1 - 1)

private theorem mem_subdivEdges {n a b : ℕ} {E : Edges} :
    (a, b) ∈ subdivEdges n E ↔
      ∃ j, ∃ hj : j < E.length, b = n + j ∧ (a = E[j].1 ∨ a = E[j].2) := by
  simp only [subdivEdges, subdivPair, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨j, hj, rfl, Or.inl (by simp [List.getElem?_eq_getElem hj])⟩
    · exact ⟨j, hj, rfl, Or.inr (by simp [List.getElem?_eq_getElem hj])⟩
  · rintro ⟨j, hj, rfl, ha | ha⟩
    · exact ⟨j, hj, Or.inl ⟨by simp [List.getElem?_eq_getElem hj, ha], rfl⟩⟩
    · exact ⟨j, hj, Or.inr ⟨by simp [List.getElem?_eq_getElem hj, ha], rfl⟩⟩

private theorem subdivInst_wellFormed {n : ℕ} {E : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, E)) : WellFormed (subdivInst (n, E)) := by
  have hn : 0 < n := hw.1
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := hw.2.2
  have hnd : (subdivEdges n E).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro j hj
      rw [List.mem_range] at hj
      have hne := (hE E[j] (List.getElem_mem hj)).2.2.1
      simp [subdivPair, List.getElem?_eq_getElem hj, hne]
    · apply List.nodup_range.pairwise_of_forall_ne
      intro j₁ _ j₂ _ hne
      apply List.disjoint_left.mpr
      rintro ⟨a, b⟩ h₁ h₂
      simp only [subdivPair, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h₂ with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hedg : ∀ e ∈ subdivEdges n E, e.1 < n + n + E.length ∧ e.2 < n + n + E.length ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ subdivEdges n E := by
    rintro ⟨a, b⟩ hab
    obtain ⟨j, hj, rfl, ha⟩ := mem_subdivEdges.mp hab
    have hlt : a < n := by
      rcases ha with rfl | rfl
      · exact (hE _ (List.getElem_mem hj)).1
      · exact (hE _ (List.getElem_mem hj)).2.1
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro hrev
    obtain ⟨k, _, hk, -⟩ := mem_subdivEdges.mp hrev
    omega
  refine ⟨⟨⟨hnd, hedg⟩, ?_, ?_⟩, ?_⟩
  · change 0 < n + n - 1; omega
  · change n + n - 1 ≤ n + n + E.length; omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < n then 0 else 1) ?_⟩
  intro u v huv
  rcases huv.2 with h | h
  · obtain ⟨j, hj, hv, hu⟩ := mem_subdivEdges.mp h
    have hlt : u.val < n := by
      rcases hu with hu | hu <;> rw [hu]
      · exact (hE _ (List.getElem_mem hj)).1
      · exact (hE _ (List.getElem_mem hj)).2.1
    have hge : ¬ v.val < n := by omega
    simp [hlt, hge]
  · obtain ⟨j, hj, hu, hv⟩ := mem_subdivEdges.mp h
    have hlt : v.val < n := by
      rcases hv with hv | hv <;> rw [hv]
      · exact (hE _ (List.getElem_mem hj)).1
      · exact (hE _ (List.getElem_mem hj)).2.1
    have hge : ¬ u.val < n := by omega
    simp [hlt, hge]

/-! ### Adjacency in the subdivided graph -/

private theorem subdiv_adj_of_lt_ge {n : ℕ} {E : Edges}
    {u v : Fin (n + n + E.length)} (hu : u.val < n) {j : ℕ} (hj : j < E.length)
    (hv : v.val = n + j) :
    (InducedPath.Graph (subdivInst (n, E))).Adj u v ↔ u.val = E[j].1 ∨ u.val = E[j].2 := by
  dsimp only [InducedPath.Graph, subdivInst]
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · obtain ⟨k, _, hk, hu'⟩ := mem_subdivEdges.mp h
      obtain rfl : k = j := by omega
      exact hu'
    · obtain ⟨k, _, hk, -⟩ := mem_subdivEdges.mp h
      omega
  · intro h
    refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ?_⟩
    exact mem_subdivEdges.mpr ⟨j, hj, hv, h⟩

private theorem subdiv_not_adj_both_lt {n : ℕ} {E : Edges}
    {u v : Fin (n + n + E.length)} (hu : u.val < n) (hv : v.val < n) :
    ¬ (InducedPath.Graph (subdivInst (n, E))).Adj u v := by
  dsimp only [InducedPath.Graph, subdivInst]
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · obtain ⟨k, _, hk, -⟩ := mem_subdivEdges.mp h
    omega
  · obtain ⟨k, _, hk, -⟩ := mem_subdivEdges.mp h
    omega

private theorem subdiv_not_adj_both_ge {n : ℕ} {E : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    {u v : Fin (n + n + E.length)} (hu : n ≤ u.val) (hv : n ≤ v.val) :
    ¬ (InducedPath.Graph (subdivInst (n, E))).Adj u v := by
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := hw.2.2
  dsimp only [InducedPath.Graph, subdivInst]
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · obtain ⟨k, hk, -, hu'⟩ := mem_subdivEdges.mp h
    have := hE _ (List.getElem_mem hk)
    rcases hu' with hu' | hu' <;> omega
  · obtain ⟨k, hk, -, hv'⟩ := mem_subdivEdges.mp h
    have := hE _ (List.getElem_mem hk)
    rcases hv' with hv' | hv' <;> omega

private theorem subdiv_adj_ge_unpack {n : ℕ} {E : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    {u v : Fin (n + n + E.length)} (hadj : (InducedPath.Graph (subdivInst (n, E))).Adj u v)
    (hv : n ≤ v.val) :
    ∃ j, ∃ hj : j < E.length, v.val = n + j ∧ u.val < n ∧ (u.val = E[j].1 ∨ u.val = E[j].2) := by
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := hw.2.2
  dsimp only [InducedPath.Graph, subdivInst] at hadj
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with h | h
  · obtain ⟨j, hj, hvb, hu⟩ := mem_subdivEdges.mp h
    have he := hE _ (List.getElem_mem hj)
    exact ⟨j, hj, hvb, by rcases hu with hu | hu <;> omega, hu⟩
  · obtain ⟨j, hj, -, hv'⟩ := mem_subdivEdges.mp h
    have he := hE _ (List.getElem_mem hj)
    rcases hv' with hv' | hv' <;> omega

/-! ### Correctness of the combinatorial reduction -/

-- Interleave the subdivision vertex of each consecutive edge along a Hamiltonian path to form an
-- induced path on `2 * n - 1` vertices.
private theorem feasible_of_hamPath {n : ℕ} {E : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    (hp : HamiltonianPathUndirectedFeasible (n, E)) :
    InducedPathFeasible (subdivInst (n, E)) := by
  obtain ⟨path, hnd, hlen, -, hadj⟩ := hp
  have hn : 0 < n := hw.1
  dsimp only at hlen
  have hi1 (i : Fin (n - 1)) : i.val < path.length := by omega
  have hi2 (i : Fin (n - 1)) : i.val + 1 < path.length := by omega
  have hex (i : Fin (n - 1)) :
      ∃ j : Fin E.length,
        (E[j.val].1 = (path[i.val]'(hi1 i)).val ∧ E[j.val].2 = (path[i.val + 1]'(hi2 i)).val) ∨
        (E[j.val].1 = (path[i.val + 1]'(hi2 i)).val ∧ E[j.val].2 = (path[i.val]'(hi1 i)).val) := by
    have ha := hadj i.val (hi2 i)
    rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at ha
    rcases ha.2 with h | h
    · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨j, hj⟩, Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩⟩
    · obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
      exact ⟨⟨j, hj⟩, Or.inr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩⟩
  choose edgeIdx hedge using hex
  have hedge_iff (i : Fin (n - 1)) (w : ℕ) :
      (w = E[(edgeIdx i).val].1 ∨ w = E[(edgeIdx i).val].2) ↔
        (w = (path[i.val]'(hi1 i)).val ∨ w = (path[i.val + 1]'(hi2 i)).val) := by
    rcases hedge i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  let f : Fin (n + n - 1) → Fin (n + n + E.length) := fun k =>
    if hk : k.val % 2 = 0 then
      ⟨(path[k.val / 2]'(by omega)).val, by have := (path[k.val / 2]'(by omega)).isLt; omega⟩
    else
      ⟨n + (edgeIdx ⟨k.val / 2, by omega⟩).val, by
        have := (edgeIdx ⟨k.val / 2, by omega⟩).isLt; omega⟩
  have hf_even {k : Fin (n + n - 1)} (hk : k.val % 2 = 0) :
      (f k).val = (path[k.val / 2]'(by omega)).val := by
    simp [f, hk]
  have hf_odd {k : Fin (n + n - 1)} (hk : k.val % 2 ≠ 0) :
      (f k).val = n + (edgeIdx ⟨k.val / 2, by omega⟩).val := by
    simp [f, hk]
  have hf_even_lt {k : Fin (n + n - 1)} (hk : k.val % 2 = 0) : (f k).val < n := by
    rw [hf_even hk]
    exact (path[k.val / 2]'(by omega)).isLt
  have hf_odd_ge {k : Fin (n + n - 1)} (hk : k.val % 2 ≠ 0) : n ≤ (f k).val := by
    rw [hf_odd hk]
    omega
  have hinj : Function.Injective f := by
    intro a b hab
    have hval := congrArg Fin.val hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
    · rw [hf_even ha, hf_even hb] at hval
      have hidx := (hnd.getElem_inj_iff).mp (Fin.ext hval)
      exact Fin.ext (by omega)
    · have := hf_even_lt ha
      have := hf_odd_ge hb
      omega
    · have := hf_odd_ge ha
      have := hf_even_lt hb
      omega
    · rw [hf_odd ha, hf_odd hb] at hval
      have heq : edgeIdx ⟨a.val / 2, by omega⟩ = edgeIdx ⟨b.val / 2, by omega⟩ :=
        Fin.ext (by omega)
      have h1 : (path[a.val / 2]'(by omega)).val = (path[b.val / 2]'(by omega)).val ∨
          (path[a.val / 2]'(by omega)).val = (path[b.val / 2 + 1]'(by omega)).val := by
        rw [← hedge_iff ⟨b.val / 2, by omega⟩]
        simp only [← heq]
        rw [hedge_iff ⟨a.val / 2, by omega⟩]
        exact Or.inl rfl
      have h2 : (path[a.val / 2 + 1]'(by omega)).val = (path[b.val / 2]'(by omega)).val ∨
          (path[a.val / 2 + 1]'(by omega)).val = (path[b.val / 2 + 1]'(by omega)).val := by
        rw [← hedge_iff ⟨b.val / 2, by omega⟩]
        simp only [← heq]
        rw [hedge_iff ⟨a.val / 2, by omega⟩]
        exact Or.inr rfl
      have hi1 : a.val / 2 = b.val / 2 ∨ a.val / 2 = b.val / 2 + 1 :=
        h1.imp (fun h => (hnd.getElem_inj_iff).mp (Fin.ext h))
          (fun h => (hnd.getElem_inj_iff).mp (Fin.ext h))
      have hi2 : a.val / 2 + 1 = b.val / 2 ∨ a.val / 2 + 1 = b.val / 2 + 1 :=
        h2.imp (fun h => (hnd.getElem_inj_iff).mp (Fin.ext h))
          (fun h => (hnd.getElem_inj_iff).mp (Fin.ext h))
      exact Fin.ext (by omega)
  have hrel_even_odd {a b : Fin (n + n - 1)} (ha : a.val % 2 = 0) (hb : b.val % 2 ≠ 0) :
      (InducedPath.Graph (subdivInst (n, E))).Adj (f a) (f b) ↔
        (SimpleGraph.pathGraph (n + n - 1)).Adj a b := by
    rw [subdiv_adj_of_lt_ge (hf_even_lt ha) (edgeIdx ⟨b.val / 2, by omega⟩).isLt (hf_odd hb),
      hf_even ha, hedge_iff ⟨b.val / 2, by omega⟩, SimpleGraph.pathGraph_adj]
    simp only
    constructor
    · rintro (h | h) <;> have hidx := (hnd.getElem_inj_iff).mp (Fin.ext h) <;> omega
    · rintro (h | h)
      · left
        have hidx : a.val / 2 = b.val / 2 := by omega
        simp [hidx]
      · right
        have hidx : a.val / 2 = b.val / 2 + 1 := by omega
        simp [hidx]
  refine ⟨n + n - 1, le_rfl, ⟨{ toFun := f, inj' := hinj, map_rel_iff' := ?_ }⟩⟩
  intro a b
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · constructor
    · intro h; exact absurd h (subdiv_not_adj_both_lt (hf_even_lt ha) (hf_even_lt hb))
    · rw [SimpleGraph.pathGraph_adj]; omega
  · exact hrel_even_odd ha hb
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.pathGraph _)]
    exact hrel_even_odd hb ha
  · constructor
    · intro h; exact absurd h (subdiv_not_adj_both_ge hw (hf_odd_ge ha) (hf_odd_ge hb))
    · rw [SimpleGraph.pathGraph_adj]; omega

-- For `n ≥ 2`, restrict any induced path of at least `2 * n - 1` vertices to `2 * n - 1`
-- vertices, alternating between original and subdivision vertices. Starting at an original vertex
-- gives a Hamiltonian path directly; starting at a subdivision vertex `n + j₀` yields `n - 1`
-- original vertices to which the other endpoint of `E[j₀]` prepends without inducing a chord back
-- to `n + j₀`.
private theorem hamPath_of_feasible {n : ℕ} {E : Edges}
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    (hf : InducedPathFeasible (subdivInst (n, E))) :
    HamiltonianPathUndirectedFeasible (n, E) := by
  have hn : 0 < n := hw.1
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := hw.2.2
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨[⟨0, Nat.zero_lt_one⟩], by simp, rfl, ?_, fun j hj => by simp at hj⟩
    intro v
    simp [Fin.eq_zero v]
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, hKm, ⟨emb⟩⟩ := hf
  change n + n - 1 ≤ m at hKm
  let g : Fin (n + n - 1) → Fin (n + n + E.length) := fun k => emb (Fin.castLE hKm k)
  have g_inj : Function.Injective g := emb.injective.comp (Fin.castLE_injective hKm)
  have g_adj (a b : Fin (n + n - 1)) :
      (InducedPath.Graph (subdivInst (n, E))).Adj (g a) (g b) ↔
        a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    simp [g, SimpleGraph.pathGraph_adj]
  have g_step_flip (k : ℕ) (hk : k + 1 < n + n - 1) :
      (g ⟨k + 1, hk⟩).val < n ↔ ¬ (g ⟨k, by omega⟩).val < n := by
    have ha := (g_adj ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)
    constructor
    · intro h1 h0
      exact subdiv_not_adj_both_lt h0 h1 ha
    · intro h0
      by_contra h1
      exact subdiv_not_adj_both_ge hw (not_lt.mp h0) (not_lt.mp h1) ha
  have g_parity : ∀ (k : ℕ) (hk : k < n + n - 1),
      (g ⟨k, hk⟩).val < n ↔ ((g ⟨0, by omega⟩).val < n ↔ k % 2 = 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [g_step_flip k hk, ih (by omega)]
      have hmod : (k + 1) % 2 = 0 ↔ ¬ k % 2 = 0 := by omega
      rw [hmod]
      tauto
  have adj_of_mid {a b c : Fin (n + n - 1)} (hab : a.val + 1 = b.val) (hbc : b.val + 1 = c.val)
      (ha : (g a).val < n) (hc : (g c).val < n) (hb : n ≤ (g b).val) :
      (HamiltonianPathUndirected.Graph (n, E)).Adj ⟨(g a).val, ha⟩ ⟨(g c).val, hc⟩ := by
    have ha1 := (g_adj a b).mpr (Or.inl hab)
    have ha2 := (g_adj c b).mpr (Or.inr hbc)
    obtain ⟨j, hj, hbv, -, hau⟩ := subdiv_adj_ge_unpack hw ha1 hb
    have hcu := (subdiv_adj_of_lt_ge hc hj hbv).mp ha2
    have hne : (g a).val ≠ (g c).val := fun h => by
      have := g_inj (Fin.ext h)
      have := congrArg Fin.val this
      omega
    rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => hne (congrArg (@Fin.val n) h), ?_⟩
    rcases hau with ha1' | ha1' <;> rcases hcu with hc1' | hc1'
    · omega
    · left; rw [ha1', hc1']; exact List.getElem_mem hj
    · right; rw [hc1', ha1']; exact List.getElem_mem hj
    · omega
  have mem_all {p : List (Fin n)} (hnd : p.Nodup) (hlen : p.length = n) : ∀ v : Fin n, v ∈ p := by
    have hcard : p.toFinset.card = Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    have huniv : p.toFinset = Finset.univ := Finset.eq_univ_of_card p.toFinset hcard
    intro v
    have hv : v ∈ p.toFinset := huniv ▸ Finset.mem_univ v
    exact List.mem_toFinset.mp hv
  by_cases h0 : (g ⟨0, by omega⟩).val < n
  · have heven (i : Fin n) : (g ⟨2 * i.val, by omega⟩).val < n :=
      (g_parity (2 * i.val) (by omega)).mpr (iff_of_true h0 (by omega))
    let path : List (Fin n) := List.ofFn fun i : Fin n => ⟨(g ⟨2 * i.val, by omega⟩).val, heven i⟩
    have hnd : path.Nodup := List.nodup_ofFn.mpr fun a b h => by
      have hv : (g ⟨2 * a.val, by omega⟩).val = (g ⟨2 * b.val, by omega⟩).val :=
        congrArg (@Fin.val n) h
      have hg := congrArg Fin.val (g_inj (Fin.ext hv))
      dsimp only at hg
      exact Fin.ext (by omega)
    have hlen : path.length = n := List.length_ofFn
    refine ⟨path, hnd, hlen, mem_all hnd hlen, fun j hj => ?_⟩
    rw [hlen] at hj
    simp only [path, List.getElem_ofFn]
    have hmid : n ≤ (g ⟨2 * j + 1, by omega⟩).val := not_lt.mp fun hlt => by
      have := (g_parity (2 * j + 1) (by omega)).mp hlt
      omega
    exact adj_of_mid (b := ⟨2 * j + 1, by omega⟩) rfl (by dsimp only; omega)
      (heven ⟨j, by omega⟩) (heven ⟨j + 1, hj⟩) hmid
  · have hodd_lt (i : Fin (n - 1)) : 2 * i.val + 1 < n + n - 1 := by omega
    have hodd (i : Fin (n - 1)) : (g ⟨2 * i.val + 1, hodd_lt i⟩).val < n :=
      (g_parity (2 * i.val + 1) (hodd_lt i)).mpr (iff_of_false h0 (by omega))
    have hge0 : n ≤ (g ⟨0, by omega⟩).val := not_lt.mp h0
    have ha01 := (g_adj ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl)
    obtain ⟨j₀, hj₀, hg0, -, hg1⟩ := subdiv_adj_ge_unpack hw ha01 hge0
    have he₀ := hE _ (List.getElem_mem hj₀)
    let v₀ : Fin n :=
      if (g ⟨1, by omega⟩).val = E[j₀].1 then ⟨E[j₀].2, he₀.2.1⟩ else ⟨E[j₀].1, he₀.1⟩
    have hv₀_end : v₀.val = E[j₀].1 ∨ v₀.val = E[j₀].2 := by
      dsimp [v₀]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hv₀_ne1 : v₀.val ≠ (g ⟨1, by omega⟩).val := by
      dsimp [v₀]
      split
      · rename_i h; rw [h]; exact Ne.symm he₀.2.2.1
      · rename_i h; exact Ne.symm h
    have hv₀_adj : (HamiltonianPathUndirected.Graph (n, E)).Adj v₀
        ⟨(g ⟨1, by omega⟩).val, hodd ⟨0, by omega⟩⟩ := by
      rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hv₀_ne1 (Fin.ext_iff.mp h), ?_⟩
      dsimp [v₀]
      split
      · rename_i h; right; rw [h]; exact List.getElem_mem hj₀
      · rename_i h
        have h2 : (g ⟨1, by omega⟩).val = E[j₀].2 := hg1.resolve_left h
        left; rw [h2]; exact List.getElem_mem hj₀
    let tail : List (Fin n) :=
      List.ofFn fun i : Fin (n - 1) => ⟨(g ⟨2 * i.val + 1, hodd_lt i⟩).val, hodd i⟩
    let path : List (Fin n) := v₀ :: tail
    have htail_nd : tail.Nodup := List.nodup_ofFn.mpr fun a b h => by
      have hv : (g ⟨2 * a.val + 1, hodd_lt a⟩).val = (g ⟨2 * b.val + 1, hodd_lt b⟩).val :=
        congrArg (@Fin.val n) h
      have hg := congrArg Fin.val (g_inj (Fin.ext hv))
      dsimp only at hg
      exact Fin.ext (by omega)
    have hv₀_not_mem : v₀ ∉ tail := by
      intro hm
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have hval : (g ⟨2 * i.val + 1, hodd_lt i⟩).val = v₀.val := Fin.ext_iff.mp hi
      by_cases hi0 : i.val = 0
      · simp only [hi0, Nat.mul_zero, Nat.zero_add] at hval
        exact hv₀_ne1 hval.symm
      · have hadj_back : (InducedPath.Graph (subdivInst (n, E))).Adj
            (g ⟨2 * i.val + 1, hodd_lt i⟩) (g ⟨0, by omega⟩) :=
          (subdiv_adj_of_lt_ge (hodd i) hj₀ hg0).mpr (hval ▸ hv₀_end)
        have hstep := (g_adj ⟨2 * i.val + 1, hodd_lt i⟩ ⟨0, by omega⟩).mp hadj_back
        simp only at hstep
        omega
    have hnd : path.Nodup := List.nodup_cons.mpr ⟨hv₀_not_mem, htail_nd⟩
    have hlen : path.length = n := by
      simp only [path, tail, List.length_cons, List.length_ofFn]; omega
    refine ⟨path, hnd, hlen, mem_all hnd hlen, fun j hj => ?_⟩
    rw [hlen] at hj
    cases j with
    | zero => simpa [path, tail] using hv₀_adj
    | succ k =>
      simp only [path, tail, List.getElem_cons_succ, List.getElem_ofFn]
      have hmid : n ≤ (g ⟨2 * k + 2, by omega⟩).val := not_lt.mp fun hlt => by
        have := (g_parity (2 * k + 2) (by omega)).mp hlt
        omega
      exact adj_of_mid (b := ⟨2 * k + 2, by omega⟩) rfl (by dsimp only; omega)
        (hodd ⟨k, by omega⟩) (hodd ⟨k + 1, by omega⟩) hmid

/-! ### Well-formedness and binary decrement on raw bit strings -/

private def gcWrap (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private def wfRaw (x : List Bool) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome &&
    !(firstFrame x).isEmpty &&
    GraphColoring.Verification.gcCheck (gcWrap x) (afterFrame x)

private theorem wfRaw_eq_true_iff {x : List Bool} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = some (n, E)) :
    wfRaw x = true ↔ HamiltonianPathUndirected.WellFormed (n, E) := by
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance) (gcWrap x) = some (n, E, n) := by
    simp only [gcWrap, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, hE, Option.map_some]
  have hpos : (!(firstFrame x).isEmpty) = true ↔ 0 < n := by
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff, ← Option.some.inj hn, Nat.pos_iff_ne_zero]
    simp only [ne_eq, decodeNat_eq_zero_iff]
  simp only [wfRaw, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, hpos,
    GraphColoring.Verification.gcCheck, hgc, hE]
  constructor
  · rintro ⟨h0, hok⟩
    exact ⟨h0, (GraphColoring.Verification.sound hok).1⟩
  · rintro ⟨h0, hnd, hsimp⟩
    refine ⟨h0, ?_⟩
    have hrecs : GraphColoring.Verification.recs E E = E.map fun e => (e.1, e.2, e.1, e.2) :=
      List.zipWith_self
    simp only [GraphColoring.Verification.ok, hrecs, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, List.all_map, List.all_eq_true, Function.comp_apply,
      GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine ⟨⟨by simp [Nat.ne_of_gt h0], fun e he => ?_⟩,
      hnd.imp_of_mem fun {e₁ e₂} he₁ he₂ hne => ?_⟩
    · obtain ⟨h1, h2, h3, -⟩ := hsimp e he
      exact (GraphColoring.Verification.single_iff n n _).mpr ⟨h1, h2, h1, h2, h3, h3⟩
    · rw [GraphColoring.Verification.pairOk_iff]
      dsimp only
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (hsimp _ he₁).2.2.2 ?_,
        fun h => h, fun h => h, fun h => h, fun h => h⟩
      rw [h.1, h.2]
      exact he₂

private theorem polyWfRaw : IsPolyTime wfRaw := by
  have hid : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode
  have hdec : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hgc := (polyPair (polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame))
    polyAfterFrame).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (hdec _ hid)
    (polyNotB (polyFirstFrame.comp polyIsEmpty))) hgc

private inductive DecMode | borrow | defer | copy

private instance instFiniteDecMode : Finite DecMode :=
  Finite.of_equiv (Fin 3)
    { toFun := ![.borrow, .defer, .copy]
      invFun := fun | .borrow => 0 | .defer => 1 | .copy => 2
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun m => by cases m <;> rfl }

private def decTrans : DecMode → Bool → DecMode × List Bool
  | .borrow, false => (.borrow, [true])
  | .borrow, true => (.defer, [])
  | .defer, b => (.copy, [false, b])
  | .copy, b => (.copy, [b])

private theorem scan_decTrans_eq (l : List Bool) :
    scan decTrans (fun _ => []) .borrow l = decBits l := by
  have hcopy (u : List Bool) : scan decTrans (fun _ => []) .copy u = u := by
    induction u with
    | nil => rfl
    | cons b u ih => simp [scan, decTrans, ih]
  have hdefer (u : List Bool) :
      scan decTrans (fun _ => []) .defer u = if u = [] then [] else false :: u := by
    cases u with
    | nil => rfl
    | cons b u => simp [scan, decTrans, hcopy]
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [scan, decTrans, decBits, ih]
    · simp [scan, decTrans, decBits, hdefer]

private theorem polyDecBitsLocal : IsPolyTime decBits := by
  have h := polyScan decTrans (fun _ => []) .borrow
  rwa [show scan decTrans (fun _ => []) .borrow = decBits from funext scan_decTrans_eq] at h

/-! ### The raw bit-string reduction -/

-- The raw helpers below are correct on bit strings decoding to well-formed undirected Hamiltonian
-- path instances; `reduce` routes undecodable and malformed inputs to `[]`, which
-- `inducedPathBipartiteDec` rejects.
private def marksE (x : List Bool) : List Bool :=
  frameMarks (afterFrame x)

private def lenERaw (x : List Bool) : List Bool :=
  encodeNat (marksE x).length

private def twoN (x : List Bool) : List Bool :=
  encodeNat (decodeNat (firstFrame x) + decodeNat (firstFrame x))

private def newN (x : List Bool) : List Bool :=
  encodeNat (decodeNat (twoN x) + decodeNat (lenERaw x))

private def newK (x : List Bool) : List Bool :=
  decBits (twoN x)

private def emitEdge (iBits x : List Bool) : List Bool :=
  let jRaw := encodeNat iBits.length
  let eRaw := frameAt jRaw (afterFrame x)
  let uRaw := normalizeNat (firstFrame eRaw)
  let vRaw := normalizeNat (afterFrame eRaw)
  let wRaw := encodeNat (decodeNat (firstFrame x) + decodeNat jRaw)
  delimit (delimit uRaw ++ wRaw) ++ delimit (delimit vRaw ++ wRaw)

private def newE (x : List Bool) : List Bool :=
  (List.range (marksE x).length).flatMap fun j => emitEdge (List.replicate j false) x

private def reduce (x : List Bool) : List Bool :=
  if wfRaw x then delimit (newN x) ++ (delimit (newE x) ++ newK x) else []

private theorem polyMarksE : IsPolyTime marksE :=
  polyAfterFrame.comp (polyScan marksStep (fun _ => []) false)

private theorem polyLenERaw : IsPolyTime lenERaw := by
  convert (polyMarksE.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame using 1
  funext x
  change encodeNat (marksE x).length = firstFrame (delimit (encodeNat (marksE x).length))
  rw [← List.append_nil (delimit _), firstFrame_delimit]

private theorem polyTwoN : IsPolyTime twoN :=
  polyEncodeAdd polyFirstFrame polyFirstFrame

private theorem polyNewN : IsPolyTime newN :=
  polyEncodeAdd polyTwoN polyLenERaw

private theorem polyNewK : IsPolyTime newK :=
  polyTwoN.comp polyDecBitsLocal

private theorem polyNewE : IsPolyTime newE := by
  have hid : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode
  refine polyTabulate polyMarksE hid (f := emitEdge) ?_
  have hj : IsPolyTime fun s => encodeNat (firstFrame s).length := by
    convert (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
      using 2 with s
    simp only [Function.comp_apply]
    rw [← List.append_nil (delimit _), firstFrame_delimit]
  have he := polyFrameAt hj (polyAfterFrame.comp polyAfterFrame)
  have hu := (he.comp polyFirstFrame).comp isPolyTime_normalizeNat
  have hv := (he.comp polyAfterFrame).comp isPolyTime_normalizeNat
  have hw := polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) hj
  exact polyAppend ((polyPack hu hw).comp polyDelimit) ((polyPack hv hw).comp polyDelimit)

private theorem polyReduce : IsPolyTime reduce :=
  polyIte polyWfRaw (polyPack polyNewN (polyPack polyNewE polyNewK)) (polyConst [])

private theorem marksE_length {x : List Bool} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = some (n, E)) :
    (marksE x).length = E.length := by
  have hE : bitDecode (α := Edges) (afterFrame x) = some E := (decode_pair_fields hx).2
  change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some E at hE
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hE
  have hlen : bs.length = E.length := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  rw [marksE, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, frameMarks_frames,
    List.length_replicate, hlen]

private theorem reduce_encode_of_wf {x : List Bool} {n : ℕ} {E : Edges}
    (hx : bitDecode (α := HamiltonianPathUndirectedInstance) x = some (n, E))
    (hw : HamiltonianPathUndirected.WellFormed (n, E)) :
    reduce x = bitEncode (subdivInst (n, E)) := by
  obtain ⟨hn, hE⟩ := decode_pair_fields hx
  have hdn : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hm : (marksE x).length = E.length := marksE_length hx
  have hwf : wfRaw x = true := (wfRaw_eq_true_iff hx).mpr hw
  have hN : newN x = bitEncode (n + n + E.length) := by
    simp [newN, twoN, lenERaw, hdn, hm, decode_encodeNat]
  have hK : newK x = bitEncode (n + n - 1) := by
    have hpos : 0 < n := hw.1
    rw [newK, twoN, hdn, show n + n = (n + n - 1) + 1 by omega, decBits_encodeNat]
    rfl
  have hE' : newE x = bitEncode (subdivEdges n E) := by
    rw [newE, hm, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, subdivEdges,
      List.flatMap_assoc]
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    have hfr := frameAt_decode hE (j := encodeNat j) (by rw [decode_encodeNat]; exact hj)
    simp only [decode_encodeNat] at hfr
    obtain ⟨hu, hv⟩ := decode_pair_fields hfr
    have hdu : decodeNat (firstFrame (frameAt (encodeNat j) (afterFrame x))) = E[j].1 :=
      Option.some.inj hu
    have hdv : decodeNat (afterFrame (frameAt (encodeNat j) (afterFrame x))) = E[j].2 :=
      Option.some.inj hv
    simp only [emitEdge, List.length_replicate, decode_encodeNat, hdn,
      normalizeNat_eq_encode_decode, hdu, hdv, List.getD_eq_getElem _ _ hj, subdivPair,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [reduce, hwf, ite_true, hN, hE', hK]
  rfl

private theorem hamPath_polyManyOneRed_inducedPathBipartite :
    Cslib.Complexity.PolyManyOneRed hamiltonianPathUndirectedDec inducedPathBipartiteDec := by
  refine ⟨reduce, polyReduce, fun x => ?_⟩
  have hnil : inducedPathBipartiteDec [] = false := by
    have h : bitDecode (α := InducedPathInstance) [] = none := rfl
    simp [inducedPathBipartiteDec, h]
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none =>
    have hwf : wfRaw x = false := by simp [wfRaw, hx]
    simp [hamiltonianPathUndirectedDec, hx, reduce, hwf, hnil]
  | some i =>
    obtain ⟨n, E⟩ := i
    by_cases hw : HamiltonianPathUndirected.WellFormed (n, E)
    · rw [reduce_encode_of_wf hx hw, hamiltonianPathUndirectedDec, inducedPathBipartiteDec, hx,
        bitDecode_bitEncode, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, hw, subdivInst_wellFormed hw, true_and]
      exact ⟨feasible_of_hamPath hw, hamPath_of_feasible hw⟩
    · have hwf : wfRaw x = false := Bool.eq_false_iff.mpr fun h =>
        hw ((wfRaw_eq_true_iff hx).mp h)
      simp [hamiltonianPathUndirectedDec, hx, hw, reduce, hwf, hnil]

/-- **SAT reduces to INDUCED PATH for bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT23]; Yannakakis (1978). -/
public theorem satDec_polyManyOneRed_inducedPathBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec inducedPathBipartiteDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    satDec_polyManyOneRed_hamiltonianPathUndirected
    hamPath_polyManyOneRed_inducedPathBipartite

end MetaMathlibExt.Complexity.NPComplete.InducedPathBipartite
