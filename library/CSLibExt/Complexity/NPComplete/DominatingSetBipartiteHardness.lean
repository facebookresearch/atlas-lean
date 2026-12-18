/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Prepare
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to DOMINATING SET on bipartite graphs

This module proves that SAT has a polynomial-time many-one reduction to DOMINATING SET on bipartite
graphs (`satDec_polyManyOneRed_dominatingSetBipartite`).

The reduction composes the library's Karp chain from SAT to exact-size VERTEX COVER
(`Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec`,
`Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec`,
`Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec`) with a reduction from VERTEX COVER
to DOMINATING SET on bipartite graphs derived here.

Given a valid VERTEX COVER instance $(k, G)$ on $n$ vertices with $k \le n$ and edge list $E$:
* the vertices of the bipartite graph $B$ are the $n$ vertices $0, \dots, n - 1$ of $G$, a hub $n$,
  a pendant leaf $n + 1$, and one subdivision vertex $n + 2 + t$ for each edge $e_t = (u_t, v_t)$
  of $G$;
* the edges of $B$ are $(n, n + 1)$, the star edges $(v, n)$ for $0 \le v < n$, and the pairs
  $(u_t, n + 2 + t)$, $(v_t, n + 2 + t)$ for each edge of $G$;
* the domination bound is $K = k + 1 > 0$.

Every edge joins $\{0, \dots, n - 1, n + 1\}$ to $\{n, n + 2, \dots, n + 1 + |E|\}$, so $B$ is
bipartite. Any dominating set of $B$ contains $n$ or $n + 1$ to dominate the leaf $n + 1$, and for
each edge $e_t$ contains $u_t$, $v_t$ or the subdivision vertex $n + 2 + t$; replacing each chosen
subdivision vertex by one endpoint yields a vertex cover of $G$ of size at most $k$, which extends
to exact size $k$ since $k \le n$. Conversely, adding the hub $n$ to a $k$-vertex cover of $G$
dominates $B$ with $k + 1$ vertices. Malformed inputs and instances with $k > n$ map to the empty
bitstring, which does not decode.

The polynomial-time machine embeds `Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare`,
`Cslib.Complexity.DensestKSubgraph.Internal.EmitEdge`, and
`Cslib.Complexity.PolynomialEncoding.UnaryNat`, and adapts the reverse triangular walk pattern of
`Cslib.Complexity.DensestKSubgraph.Internal.CliqueRow` and `CliqueWalk` to emit subdivision, star,
and pendant edges.

## References

* A. A. Bertossi, "Dominating sets for split and bipartite graphs", Information Processing Letters
  19(1) (1984), 37-40, doi:10.1016/0020-0190(84)90126-1 (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT2] DOMINATING SET (not read; unverified).
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSet
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)
open Computability (encodeNat)

/-! ### Bipartite graph construction and combinatorial correctness -/

private def subdivEdges (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (u, v) :: ps => subdivEdges (c + 1) ps ++ [(u, c), (v, c)]

private def starEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map (·, n)

private def bipEdges (n : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (n, n + 1) :: (starEdges n ++ subdivEdges (n + 2) ps)

private def bipInst (k n : ℕ) (ps : List (ℕ × ℕ)) : DominatingSetInstance :=
  (n + 2 + ps.length, bipEdges n ps, k + 1)

private theorem subdivEdges_append (c : ℕ) (ps qs : List (ℕ × ℕ)) :
    subdivEdges c (ps ++ qs) = subdivEdges (c + ps.length) qs ++ subdivEdges c ps := by
  induction ps generalizing c with
  | nil => simp [subdivEdges]
  | cons e ps ih =>
    obtain ⟨u, v⟩ := e
    simp only [List.cons_append, subdivEdges, List.length_cons, ih, List.append_assoc]
    rw [show c + 1 + ps.length = c + (ps.length + 1) by omega]

private theorem mem_subdivEdges {c : ℕ} {ps : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ subdivEdges c ps ↔
      ∃ idx : Fin ps.length, e = (ps[idx].1, c + idx.val) ∨ e = (ps[idx].2, c + idx.val) := by
  induction ps generalizing c with
  | nil =>
    simp [subdivEdges]
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    simp only [subdivEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro (⟨idx, h⟩ | rfl | rfl)
      · refine ⟨idx.succ, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 idx.val] using h
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inl rfl⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Or.inr rfl⟩
    · rintro ⟨⟨idx, hidx⟩, h⟩
      cases idx with
      | zero =>
        simp only [Nat.add_zero] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      | succ j =>
        refine Or.inl ⟨⟨j, Nat.lt_of_succ_lt_succ hidx⟩, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

private theorem subdivEdges_nodup {c : ℕ} {ps : List (ℕ × ℕ)} (h : ∀ e ∈ ps, e.1 ≠ e.2) :
    (subdivEdges c ps).Nodup := by
  induction ps generalizing c with
  | nil => simp [subdivEdges]
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    have huv : u ≠ v := h (u, v) (by simp)
    rw [subdivEdges, List.nodup_append]
    refine ⟨ih fun e he => h e (List.mem_cons_of_mem _ he), ?_, ?_⟩
    · simp [huv]
    · intro a ha b hb hab
      subst hab
      obtain ⟨idx, hidx⟩ := mem_subdivEdges.mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hidx with rfl | rfl <;> rcases hb with hb | hb <;>
        simp only [Prod.mk.injEq] at hb <;> omega

private theorem bipEdges_bounds {n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ e ∈ ps, e.1 < e.2 ∧ e.2 < n) {e : ℕ × ℕ} (he : e ∈ bipEdges n ps) :
    e.1 < e.2 ∧ e.2 < n + 2 + ps.length := by
  simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
    List.mem_range, mem_subdivEdges] at he
  rcases he with rfl | ⟨v, hv, rfl⟩ | ⟨idx, hidx⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨hv, by omega⟩
  · have hp := hps ps[idx] (List.getElem_mem _)
    rcases hidx with rfl | rfl <;> exact ⟨by omega, by omega⟩

private theorem bipEdges_nodup {n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ e ∈ ps, e.1 < e.2 ∧ e.2 < n) : (bipEdges n ps).Nodup := by
  rw [bipEdges, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    simp only [List.mem_append, starEdges, List.mem_map, List.mem_range, mem_subdivEdges] at hmem
    rcases hmem with ⟨v, hv, h⟩ | ⟨idx, h | h⟩ <;> simp only [Prod.mk.injEq] at h <;> omega
  · rw [List.nodup_append]
    refine ⟨List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1),
      subdivEdges_nodup fun e he => (hps e he).1.ne, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [starEdges, List.mem_map, List.mem_range] at ha
    obtain ⟨v, _, rfl⟩ := ha
    obtain ⟨idx, h | h⟩ := mem_subdivEdges.mp hb <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem bipInst_isBipartite {k n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ e ∈ ps, e.1 < e.2 ∧ e.2 < n) :
    (DominatingSet.Graph (bipInst k n ps)).IsBipartite := by
  let col : Fin (n + 2 + ps.length) → Fin 2 :=
    fun v => if v.val < n ∨ v.val = n + 1 then 0 else 1
  have hedge : ∀ e ∈ bipEdges n ps,
      (if e.1 < n ∨ e.1 = n + 1 then (0 : Fin 2) else 1) ≠
        (if e.2 < n ∨ e.2 = n + 1 then 0 else 1) := by
    intro e he
    simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
      List.mem_range, mem_subdivEdges] at he
    rcases he with rfl | ⟨v, hv, rfl⟩ | ⟨idx, hidx⟩
    · simp
    · simp [hv]
    · have hp : ps[idx.val].1 < ps[idx.val].2 ∧ ps[idx.val].2 < n := hps _ (List.getElem_mem _)
      have h1 : ps[idx.val].1 < n := hp.1.trans hp.2
      have h2 : ps[idx.val].2 < n := hp.2
      have h3 : ¬(n + 2 + idx.val < n) := by omega
      have h4 : n + 2 + idx.val ≠ n + 1 := by omega
      rcases hidx with rfl | rfl
      · simp [h1, h3, h4]
      · simp [h2, h3, h4]
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro a b hab
  simp only [DominatingSet.Graph, bipInst, edgeGraph] at hab
  rcases hab.2 with h | h
  · exact hedge (a.val, b.val) h
  · exact (hedge (b.val, a.val) h).symm

private theorem bipInst_wellFormed {k n : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ e ∈ ps, e.1 < e.2 ∧ e.2 < n) : WellFormed (bipInst k n ps) := by
  refine ⟨⟨bipEdges_nodup hps, fun e he => ?_⟩, bipInst_isBipartite hps, Nat.succ_pos k⟩
  have hb := bipEdges_bounds hps he
  exact ⟨hb.1.trans hb.2, hb.2, hb.1.ne, fun hr => hb.1.not_gt (bipEdges_bounds hps hr).1⟩

private theorem feasible_bipInst_iff {k n : ℕ} {ps : List (ℕ × ℕ)} (hk : k ≤ n)
    (hps : ∀ e ∈ ps, e.1 < e.2 ∧ e.2 < n) :
    DominatingSetFeasible (bipInst k n ps) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (edgeGraph n ps).IsVertexCover (s : Set (Fin n)) := by
  dsimp only [DominatingSetFeasible, DominatingSet.Graph, bipInst]
  let N := n + 2 + ps.length
  let hub : Fin N := ⟨n, by omega⟩
  let leaf : Fin N := ⟨n + 1, by omega⟩
  have hAdj_iff : ∀ u v : Fin N, (edgeGraph N (bipEdges n ps)).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ bipEdges n ps ∨ (v.val, u.val) ∈ bipEdges n ps) := fun _ _ =>
    SimpleGraph.fromRel_adj _ _ _
  constructor
  · rintro ⟨D, hDcard, hDdom⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hk0 : k = 0 := by omega
      refine ⟨∅, by simp [hk0], fun u _ _ => Fin.elim0 u⟩
    · have hhub_or_leaf : hub ∈ D ∨ leaf ∈ D := by
        rcases hDdom leaf with hl | ⟨u, hu, hadj⟩
        · exact Or.inr hl
        · rw [hAdj_iff] at hadj
          rcases hadj.2 with hmem | hmem
          · simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
              List.mem_range, mem_subdivEdges, Prod.mk.injEq, leaf] at hmem
            rcases hmem with ⟨hu_eq, _⟩ | ⟨_, _, _, h⟩ | ⟨idx, ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact Or.inl (by convert hu; exact Fin.ext hu_eq.symm)
            · omega
            · omega
            · omega
          · simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
              List.mem_range, mem_subdivEdges, Prod.mk.injEq, leaf] at hmem
            rcases hmem with ⟨h, _⟩ | ⟨_, hv, h, _⟩ | ⟨idx, ⟨h, _⟩ | ⟨h, _⟩⟩
            · omega
            · omega
            · have hp := hps ps[idx] (List.getElem_mem _); omega
            · have hp := hps ps[idx] (List.getElem_mem _); omega
      let D' : Finset (Fin N) := (D.erase hub).erase leaf
      have hD'card : D'.card ≤ k := by
        by_cases hh : hub ∈ D
        · have h1 : (D.erase hub).card = D.card - 1 := Finset.card_erase_of_mem hh
          have h2 : D'.card ≤ (D.erase hub).card := Finset.card_erase_le
          omega
        · have hl : leaf ∈ D := hhub_or_leaf.resolve_left hh
          have h1 : D.erase hub = D := Finset.erase_eq_of_notMem hh
          have h2 : D'.card = D.card - 1 := by
            simp only [D', h1]
            exact Finset.card_erase_of_mem hl
          omega
      let proj : Fin N → Fin n := fun x =>
        if hx : x.val < n then ⟨x.val, hx⟩
        else if hsub : n + 2 ≤ x.val then
          let idx : Fin ps.length := ⟨x.val - (n + 2), by omega⟩
          ⟨ps[idx].1, (hps ps[idx] (List.getElem_mem _)).1.trans
            (hps ps[idx] (List.getElem_mem _)).2⟩
        else ⟨0, hn⟩
      let S₀ : Finset (Fin n) := D'.image proj
      have hS₀card : S₀.card ≤ k := Finset.card_image_le.trans hD'card
      have hS₀cov : (edgeGraph n ps).IsVertexCover (S₀ : Set (Fin n)) := by
        have hpair : ∀ (e : ℕ × ℕ) (he : e ∈ ps),
            (⟨e.1, (hps e he).1.trans (hps e he).2⟩ : Fin n) ∈ S₀ ∨
              (⟨e.2, (hps e he).2⟩ : Fin n) ∈ S₀ := by
          intro e he
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
          let w : Fin N := ⟨n + 2 + i, by omega⟩
          have hw_ne_hub : w ≠ hub := fun h => by
            have := congrArg Fin.val h; simp only [w, hub] at this; omega
          have hw_ne_leaf : w ≠ leaf := fun h => by
            have := congrArg Fin.val h; simp only [w, leaf] at this; omega
          rcases hDdom w with hwD | ⟨z, hzD, hadj⟩
          · have hwD' : w ∈ D' := Finset.mem_erase.mpr
              ⟨hw_ne_leaf, Finset.mem_erase.mpr ⟨hw_ne_hub, hwD⟩⟩
            left
            refine Finset.mem_image.mpr ⟨w, hwD', ?_⟩
            have hw1 : ¬ w.val < n := by dsimp [w]; omega
            have hw2 : n + 2 ≤ w.val := by simp [w]
            simp only [proj, hw1, ↓reduceDIte, hw2]
            ext
            simp only [w, Nat.add_sub_cancel_left]
            rfl
          · rw [hAdj_iff] at hadj
            have hmem : (z.val, n + 2 + i) ∈ bipEdges n ps := by
              rcases hadj.2 with h | h
              · exact h
              · exfalso
                simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
                  List.mem_range, mem_subdivEdges, Prod.mk.injEq, w] at h
                rcases h with ⟨h, _⟩ | ⟨_, hv, h, _⟩ | ⟨idx, ⟨h, _⟩ | ⟨h, _⟩⟩
                · omega
                · omega
                · have hp := hps ps[idx] (List.getElem_mem _); omega
                · have hp := hps ps[idx] (List.getElem_mem _); omega
            simp only [bipEdges, List.mem_cons, List.mem_append, starEdges, List.mem_map,
              List.mem_range, mem_subdivEdges, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨idx, ⟨hz, hi'⟩ | ⟨hz, hi'⟩⟩
            · omega
            · omega
            · have hidx : idx.val = i := by omega
              have hz_lt : z.val < n := by
                rw [hz]; exact (hps ps[idx] (List.getElem_mem _)).1.trans
                  (hps ps[idx] (List.getElem_mem _)).2
              have hzD' : z ∈ D' := Finset.mem_erase.mpr
                ⟨fun h => by have := congrArg Fin.val h; simp [leaf] at this; omega,
                 Finset.mem_erase.mpr
                  ⟨fun h => by have := congrArg Fin.val h; simp [hub] at this; omega, hzD⟩⟩
              left
              refine Finset.mem_image.mpr ⟨z, hzD', ?_⟩
              simp only [proj, hz_lt, ↓reduceDIte]
              ext; simp [hz, hidx]
            · have hidx : idx.val = i := by omega
              have hz_lt : z.val < n := by
                rw [hz]; exact (hps ps[idx] (List.getElem_mem _)).2
              have hzD' : z ∈ D' := Finset.mem_erase.mpr
                ⟨fun h => by have := congrArg Fin.val h; simp [leaf] at this; omega,
                 Finset.mem_erase.mpr
                  ⟨fun h => by have := congrArg Fin.val h; simp [hub] at this; omega, hzD⟩⟩
              right
              refine Finset.mem_image.mpr ⟨z, hzD', ?_⟩
              simp only [proj, hz_lt, ↓reduceDIte]
              ext; simp [hz, hidx]
        intro u v huv
        simp only [edgeGraph, SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with h | h
        · simpa using hpair (u.val, v.val) h
        · exact (by simpa using hpair (v.val, u.val) h : v ∈ S₀ ∨ u ∈ S₀).symm
      obtain ⟨S, hS₀S, _, hScard⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ S₀) hS₀card (by simpa using hk)
      exact ⟨S, hScard, hS₀cov.subset hS₀S⟩
  · rintro ⟨s, hscard, hscov⟩
    let emb : Fin n ↪ Fin N := ⟨fun x => ⟨x.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    let D : Finset (Fin N) := insert hub (s.map emb)
    refine ⟨D, ?_, ?_⟩
    · calc D.card ≤ (s.map emb).card + 1 := Finset.card_insert_le _ _
        _ = k + 1 := by simp [hscard]
    · intro w
      by_cases hw1 : w.val < n
      · right
        refine ⟨hub, Finset.mem_insert_self _ _, (hAdj_iff hub w).mpr ⟨?_, Or.inr ?_⟩⟩
        · intro h; have := congrArg Fin.val h; simp [hub] at this; omega
        · simp [bipEdges, starEdges, hub, hw1]
      · by_cases hw2 : w.val = n
        · left
          have : w = hub := Fin.ext hw2
          exact this ▸ Finset.mem_insert_self _ _
        · by_cases hw3 : w.val = n + 1
          · right
            refine ⟨hub, Finset.mem_insert_self _ _, (hAdj_iff hub w).mpr ⟨?_, Or.inl ?_⟩⟩
            · intro h; have := congrArg Fin.val h; simp [hub] at this; omega
            · simp [bipEdges, hub, hw3]
          · right
            have hsub : n + 2 ≤ w.val := by omega
            have hw_lt : w.val < n + 2 + ps.length := w.isLt
            let idx : Fin ps.length := ⟨w.val - (n + 2), by omega⟩
            have hp := hps ps[idx] (List.getElem_mem _)
            let u : Fin n := ⟨ps[idx].1, hp.1.trans hp.2⟩
            let v : Fin n := ⟨ps[idx].2, hp.2⟩
            have huv : (edgeGraph n ps).Adj u v := by
              simp only [edgeGraph, SimpleGraph.fromRel_adj]
              exact ⟨fun h => hp.1.ne (congrArg Fin.val h), Or.inl (List.getElem_mem _)⟩
            rcases hscov huv with hu | hv
            · refine ⟨emb u, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hu),
                (hAdj_iff (emb u) w).mpr ⟨?_, Or.inl ?_⟩⟩
              · intro h
                have hv' : (emb u).val = w.val := congrArg Fin.val h
                have heu : (emb u).val = ps[idx].1 := rfl
                omega
              · simp only [bipEdges, List.mem_cons, List.mem_append, mem_subdivEdges]
                refine Or.inr (Or.inr ⟨idx, Or.inl ?_⟩)
                exact Prod.ext rfl (by simp [idx, Nat.add_sub_cancel' hsub])
            · refine ⟨emb v, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv),
                (hAdj_iff (emb v) w).mpr ⟨?_, Or.inl ?_⟩⟩
              · intro h
                have hv' : (emb v).val = w.val := congrArg Fin.val h
                have hev : (emb v).val = ps[idx].2 := rfl
                omega
              · simp only [bipEdges, List.mem_cons, List.mem_append, mem_subdivEdges]
                refine Or.inr (Or.inr ⟨idx, Or.inr ?_⟩)
                exact Prod.ext rfl (by simp [idx, Nat.add_sub_cancel' hsub])

private def revEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  markedEdges (CliqueWalk.revPairsPrefix n n) bits.reverse

private theorem revEdges_mem_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    {e : ℕ × ℕ} : e ∈ revEdges n bits ↔ e ∈ CliqueCorrect.edgesOfBits n bits := by
  have hzip : (pairs n).reverse.zip bits.reverse = ((pairs n).zip bits).reverse := by
    refine List.ext_getElem (by simp [hb]) fun t h1 h2 => ?_
    simp only [List.getElem_zip, List.getElem_reverse, List.length_zip, hb, min_self]
  unfold revEdges CliqueCorrect.edgesOfBits markedEdges
  rw [CliqueWalk.revPairs_eq, hzip, List.filterMap_reverse, List.mem_reverse]

private theorem revEdges_bounds {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    {e : ℕ × ℕ} (he : e ∈ revEdges n bits) : e.1 < e.2 ∧ e.2 < n := by
  rw [revEdges_mem_iff hb] at he
  obtain ⟨⟨p, b⟩, hmem, hfb⟩ := List.mem_filterMap.mp he
  cases b with
  | false => cases hfb
  | true =>
    obtain rfl : p = e := Option.some.inj hfb
    exact mem_pairs.mp (List.of_mem_zip hmem).1

private theorem edgeGraph_revEdges_eq {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) : edgeGraph n (revEdges n bits) = toGraph n bits := by
  have hmem_pair : ∀ {a b : ℕ}, a < b → b < n →
      ((a, b) ∈ revEdges n bits ↔ adjBits n bits a b = true) := by
    intro a b hab hbn
    rw [revEdges_mem_iff hb]
    have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
    have hlook (c : Bool) (h : ((a, b), c) ∈ (pairs n).zip bits) : adjBits n bits a b = c := by
      rw [adjBits, min_eq_left hab.le, max_eq_right hab.le,
        KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) h]
      rfl
    simp only [CliqueCorrect.edgesOfBits, markedEdges, List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, c⟩, hm, hc⟩
      cases c with
      | false => cases hc
      | true =>
        obtain rfl : p = (a, b) := Option.some.inj hc
        exact hlook true hm
    · intro hadj
      have hm : (a, b) ∈ ((pairs n).zip bits).map Prod.fst := by
        rw [hkeys]; exact mem_pairs.mpr ⟨hab, hbn⟩
      obtain ⟨⟨p, c⟩, hmc, rfl : p = (a, b)⟩ := List.mem_map.mp hm
      have hct : c = true := (hlook c hmc).symm.trans hadj
      subst hct
      exact ⟨((a, b), true), hmc, rfl⟩
  ext u v
  simp only [edgeGraph, SimpleGraph.fromRel_adj, toGraph]
  refine and_congr_right fun huv => ?_
  rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
  · have hno : (v.val, u.val) ∉ revEdges n bits := fun h =>
      hlt.not_gt (revEdges_bounds hb h).1
    simp only [hno, or_false]
    exact hmem_pair hlt v.isLt
  · have hno : (u.val, v.val) ∉ revEdges n bits := fun h =>
      hgt.not_gt (revEdges_bounds hb h).1
    simp only [hno, false_or]
    rw [adjBits_comm]
    exact hmem_pair hgt u.isLt

private def vcToDomBip (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (bipInst k n (revEdges n bits))
    else []
  | none => []

private theorem vertexCoverDec_eq_dominatingSetBipartiteDec (x : List Bool) :
    vertexCoverDec x = dominatingSetBipartiteDec (vcToDomBip x) := by
  have hnil : dominatingSetBipartiteDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [vcToDomBip, hx, hnil]
    exact kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [vcToDomBip, hx]
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · obtain ⟨hbits, hkn⟩ := h
      have hps : ∀ e ∈ revEdges n bits, e.1 < e.2 ∧ e.2 < n := fun _ he => revEdges_bounds hbits he
      simp only [hbits, hkn, and_self, ↓reduceIte, true_and, dominatingSetBipartiteDec,
        bitDecode_bitEncode, decide_eq_true_eq]
      rw [and_iff_right (bipInst_wellFormed hps), feasible_bipInst_iff hkn hps,
        edgeGraph_revEdges_eq hbits]
    · simp only [h, ↓reduceIte, hnil, Bool.false_eq_true, iff_false]
      rintro ⟨hbits, s, hscard, -⟩
      have hle : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact h ⟨hbits, hscard ▸ hle⟩

/-! ### Polynomial-time TM2 reduction machine -/

private inductive EmitSite | subJ | subI | star | pend
  deriving DecidableEq

private inductive K
  | prep (k : CliquePrepare.K)
  | edge (k : EmitEdge.K)
  | code (k : EmitSS.K)
  | row | col | left | dist | nextV | tmp | t1 | t2 | buffer
  deriving DecidableEq

private noncomputable instance instFintypeK : Fintype K := Fintype.ofList
  ([K.row, .col, .left, .dist, .nextV, .tmp, .t1, .t2, .buffer] ++
    (Finset.univ : Finset CliquePrepare.K).toList.map .prep ++
    (Finset.univ : Finset EmitEdge.K).toList.map .edge ++
    (Finset.univ : Finset EmitSS.K).toList.map .code)
  (by intro k; cases k <;> simp)

@[reducible] private def Γ : K → Type
  | .prep k => CliquePrepare.Γ k
  | .edge k => EmitEdge.Γ k
  | .code k => EmitSS.Γ k
  | .buffer => Bool
  | .row | .col | .left | .dist | .nextV | .tmp | .t1 | .t2 => Sym

private inductive Lab
  | prep (l : CliquePrepare.Lab)
  | cmpKN | cmpKN1 (o : Ordering) | cmpKN2 (o : Ordering)
  | initI1 | initI2 | initC01 | initC02 | initC1 | initC2
  | walkHead | cpJ | restJ | incJ | cpD | restD
  | rowHead | rowBit | incC | rowNext | rowReset | incD
  | starInit1 | starInit2 | starHead
  | cpA1 (s : EmitSite) | cpA2 (s : EmitSite)
  | cpB1 (s : EmitSite) | cpB2 (s : EmitSite)
  | pendInc
  | emit (s : EmitSite) (l : EmitEdge.Lab)
  | incK | code (isN : Bool) (l : UnaryNat.Lab) | edges | unreverse | done
  deriving DecidableEq

private noncomputable instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([Lab.cmpKN, .initI1, .initI2, .initC01, .initC02, .initC1, .initC2,
      .walkHead, .cpJ, .restJ, .incJ, .cpD, .restD,
      .rowHead, .rowBit, .incC, .rowNext, .rowReset, .incD,
      .starInit1, .starInit2, .starHead, .pendInc, .incK, .edges, .unreverse, .done] ++
    (Finset.univ : Finset CliquePrepare.Lab).toList.map .prep ++
    ([Ordering.lt, .eq, .gt].map .cmpKN1) ++
    ([Ordering.lt, .eq, .gt].map .cmpKN2) ++
    ([EmitSite.subJ, .subI, .star, .pend].map .cpA1) ++
    ([EmitSite.subJ, .subI, .star, .pend].map .cpA2) ++
    ([EmitSite.subJ, .subI, .star, .pend].map .cpB1) ++
    ([EmitSite.subJ, .subI, .star, .pend].map .cpB2) ++
    ([EmitSite.subJ, .subI, .star, .pend].flatMap fun s =>
      (Finset.univ : Finset EmitEdge.Lab).toList.map (.emit s)) ++
    ([false, true].flatMap fun b =>
      (Finset.univ : Finset UnaryNat.Lab).toList.map (.code b)))
  (by
    intro l
    cases l with
    | cmpKN1 o | cmpKN2 o => cases o <;> simp
    | cpA1 s | cpA2 s | cpB1 s | cpB2 s => cases s <;> simp
    | emit s l => cases s <;> simp
    | code b l => cases b <;> simp
    | _ => simp)

private def prepEmb : SEmb CliquePrepare.Γ Γ where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl _

private def edgeEmb : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

private def codeSlot (isN : Bool) : EmitSS.K → K
  | .A => if isN then .nextV else .prep .sizeK
  | k => .code k

private def codeEmb (isN : Bool) : SEmb EmitSS.Γ Γ where
  e := codeSlot isN
  inj a b h := by cases isN <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> cases isN <;> exact Equiv.refl _

private def prepLabel : CliquePrepare.Lab → Lab
  | .good => .cmpKN
  | .bad => .done
  | l => .prep l

private def emitNext : EmitSite → Lab
  | .subJ => .cpA1 .subI
  | .subI => .incC
  | .star => .starHead
  | .pend => .incK

private def emitLabel (s : EmitSite) : EmitEdge.Lab → Lab
  | .done => emitNext s
  | l => .emit s l

private def codeLabel (isN : Bool) : UnaryNat.Lab → Lab
  | .done => if isN then .done else .edges
  | l => .code isN l

private def srcA : EmitSite → K
  | .subJ => .col
  | .subI => .row
  | .star => .row
  | .pend => .prep .n

private def srcB : EmitSite → K
  | .subJ => .nextV
  | .subI => .nextV
  | .star => .prep .n
  | .pend => .prep .n

private def unitA : (s : EmitSite) → Γ (srcA s)
  | .subJ | .subI | .star | .pend => EmitSS.U

private def unitB : (s : EmitSite) → Γ (srcB s)
  | .subJ | .subI | .star | .pend => EmitSS.U

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS prepEmb prepLabel (CliquePrepare.prog l)
  | .cmpKN => cmpStep (.prep .sizeK) (.prep .n) .t1 .t2 EmitSS.U EmitSS.U .cmpKN
      (.cmpKN1 .lt) (.cmpKN1 .eq) (.cmpKN1 .gt)
  | .cmpKN1 o => xfer .t1 [⟨.prep .sizeK, EmitSS.U⟩] (.cmpKN1 o) (.cmpKN2 o)
  | .cmpKN2 o => xfer .t2 [⟨.prep .n, EmitSS.U⟩] (.cmpKN2 o) (if o = .gt then .done else .initI1)
  | .initI1 => xfer (.prep .n) [⟨.row, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .initI1 .initI2
  | .initI2 => xfer .tmp [⟨.prep .n, EmitSS.U⟩] .initI2 .initC01
  | .initC01 => xfer (.prep .n) [⟨.nextV, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .initC01 .initC02
  | .initC02 => xfer .tmp [⟨.prep .n, EmitSS.U⟩] .initC02 .initC1
  | .initC1 => incr .nextV EmitSS.U .initC2
  | .initC2 => incr .nextV EmitSS.U .walkHead
  | .walkHead => decr .row .starInit1 .cpJ
  | .cpJ => xfer .row [⟨.col, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .cpJ .restJ
  | .restJ => xfer .tmp [⟨.row, EmitSS.U⟩] .restJ .incJ
  | .incJ => incr .col EmitSS.U .cpD
  | .cpD => xfer .dist [⟨.left, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .cpD .restD
  | .restD => xfer .tmp [⟨.dist, EmitSS.U⟩] .restD .rowHead
  | .rowHead => decr .left .rowReset .rowBit
  | .rowBit => .pop (.prep .matrix) (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .cpA1 .subJ) (.goto fun _ => .rowNext)
  | .incC => incr .nextV EmitSS.U .rowNext
  | .rowNext => incr .col EmitSS.U .rowHead
  | .rowReset => xfer .col [] .rowReset .incD
  | .incD => incr .dist EmitSS.U .walkHead
  | .starInit1 => xfer (.prep .n) [⟨.row, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] .starInit1 .starInit2
  | .starInit2 => xfer .tmp [⟨.prep .n, EmitSS.U⟩] .starInit2 .starHead
  | .starHead => decr .row (.cpA1 .pend) (.cpA1 .star)
  | .cpA1 s => xfer (srcA s) [⟨.edge (.local .A), EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] (.cpA1 s) (.cpA2 s)
  | .cpA2 s => xfer .tmp [⟨srcA s, unitA s⟩] (.cpA2 s) (.cpB1 s)
  | .cpB1 s => xfer (srcB s) [⟨.edge .second, EmitSS.U⟩, ⟨.tmp, EmitSS.U⟩] (.cpB1 s) (.cpB2 s)
  | .cpB2 s => xfer .tmp [⟨srcB s, unitB s⟩] (.cpB2 s)
      (if s = .pend then .pendInc else .emit s (.code false (.emit .hv)))
  | .pendInc => incr (.edge .second) EmitSS.U (.emit .pend (.code false (.emit .hv)))
  | .emit s l => mapS edgeEmb (emitLabel s) (EmitEdge.prog l)
  | .incK => incr (.prep .sizeK) EmitSS.U (.code false (.emit .hv))
  | .code isN l => mapS (codeEmb isN) (codeLabel isN) (UnaryNat.prog isN l)
  | .edges => emitFrame (.edge .output) .buffer some id .edges .unreverse
  | .unreverse => moveB .buffer (.code .O) some id .unreverse (.code true (.emit .hv))
  | .done => .halt

private theorem prep_ok : Embeds prepEmb prepLabel CliquePrepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem edge_ok (s : EmitSite) : Embeds edgeEmb (emitLabel s) EmitEdge.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem code_ok (isN : Bool) : Embeds (codeEmb isN) (codeLabel isN)
    (UnaryNat.prog isN) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Stack state invariants and execution proofs -/

private def mkState (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits : List Bool) (i j left d c : ℕ) (out : List Bool) : (k : K) → List (Γ k)
  | .prep .matrix => bits
  | .prep k => P k
  | .edge .output => out
  | .edge _ => []
  | .code _ => []
  | .row => cnt EmitSS.U i
  | .col => cnt EmitSS.U j
  | .left => cnt EmitSS.U left
  | .dist => cnt EmitSS.U d
  | .nextV => cnt EmitSS.U c
  | .tmp | .t1 | .t2 | .buffer => []

private theorem mkState_update_row (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits out : List Bool) (i i' j left d c : ℕ) :
    update (mkState P bits i j left d c out) .row (cnt EmitSS.U i') =
      mkState P bits i' j left d c out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem mkState_update_col (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits out : List Bool) (i j j' left d c : ℕ) :
    update (mkState P bits i j left d c out) .col (cnt EmitSS.U j') =
      mkState P bits i j' left d c out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem mkState_update_left (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits out : List Bool) (i j left left' d c : ℕ) :
    update (mkState P bits i j left d c out) .left (cnt EmitSS.U left') =
      mkState P bits i j left' d c out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem mkState_update_dist (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits out : List Bool) (i j left d d' c : ℕ) :
    update (mkState P bits i j left d c out) .dist (cnt EmitSS.U d') =
      mkState P bits i j left d' c out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem mkState_update_nextV (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits out : List Bool) (i j left d c c' : ℕ) :
    update (mkState P bits i j left d c out) .nextV (cnt EmitSS.U c') =
      mkState P bits i j left d c' out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem mkState_update_matrix (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits bits' out : List Bool) (i j left d c : ℕ) :
    update (mkState P bits i j left d c out) (.prep .matrix) bits' =
      mkState P bits' i j left d c out := by
  funext s
  cases s with
  | prep s => cases s <;> rfl
  | edge s => cases s <;> rfl
  | _ => rfl

private theorem site_run (s : EmitSite) (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (bits : List Bool) (i j left d c : ℕ) (out : List Bool) (v : Bool) (a b : ℕ)
    (ha : mkState P bits i j left d c out (srcA s) = cnt (unitA s) a)
    (hb : mkState P bits i j left d c out (srcB s) = cnt (unitB s) b) :
    ∃ w, RunLe prog (718 * (a + b + 1) + 625)
      ⟨some (.cpA1 s), v, mkState P bits i j left d c out⟩
      ⟨some (emitNext s), w, mkState P bits i j left d c
        (delimit (bitEncode (a, if s = .pend then b + 1 else b)) ++ out)⟩ := by
  let S := mkState P bits i j left d c out
  have hAt : srcA s ≠ .tmp := by cases s <;> decide
  have hAe : srcA s ≠ .edge (.local .A) := by cases s <;> decide
  have hBt : srcB s ≠ .tmp := by cases s <;> decide
  have hBe : srcB s ≠ .edge .second := by cases s <;> decide
  have hBA : srcB s ≠ .edge (.local .A) := by cases s <;> decide
  let S₁ := update S (.edge (.local .A)) (cnt EmitSS.U a)
  let S₂ := update S₁ (.edge .second) (cnt EmitSS.U b)
  have r₁ : Run prog (2 * a + 2) ⟨some (.cpA1 s), v, S⟩ ⟨some (.cpB1 s), false, S₁⟩ :=
    copy_run (M := prog) (l₁ := .cpA1 s) (l₂ := .cpA2 s) (next := .cpB1 s)
      rfl rfl hAe hAt (by decide) a 0 v S ha rfl rfl
  have r₂ : Run prog (2 * b + 2) ⟨some (.cpB1 s), false, S₁⟩
      ⟨some (if s = .pend then .pendInc else .emit s (.code false (.emit .hv))), false, S₂⟩ :=
    copy_run (M := prog) (l₁ := .cpB1 s) (l₂ := .cpB2 s)
      (next := if s = .pend then .pendInc else .emit s (.code false (.emit .hv)))
      rfl rfl hBe hBt (by decide) b 0 false S₁
      (by simp only [S₁, update_of_ne hBA]; exact hb) rfl rfl
  let b' := if s = .pend then b + 1 else b
  let S₃ := update S₁ (.edge .second) (cnt EmitSS.U b')
  have r₃ : RunLe prog 1
      ⟨some (if s = .pend then .pendInc else .emit s (.code false (.emit .hv))), false, S₂⟩
      ⟨some (.emit s (.code false (.emit .hv))), false, S₃⟩ := by
    cases s with
    | pend =>
      have hinc := incr_run (M := prog) (self := .pendInc) rfl false S₂
      have he : update S₂ (.edge .second) (EmitSS.U :: S₂ (.edge .second)) = S₃ := by
        simp [S₃, S₂, b', cnt_succ]
      rw [he] at hinc
      exact hinc.le le_rfl
    | subJ | subI | star =>
      exact RunLe.refl _ _
  let inE : (k : EmitEdge.K) → List (EmitEdge.Γ k)
    | .local .A => cnt EmitSS.U a
    | .second => cnt EmitSS.U b'
    | .output => out
    | _ => []
  obtain ⟨w, T, hr, ho, hta, hts, hth, htt, htx, htO, htb, htf⟩ :=
    EmitEdge.run a b' out false inE rfl rfl rfl rfl rfl rfl rfl rfl
  have hAg : Agree edgeEmb inE S₃ := by
    intro k
    change S₃ (.edge k) = (inE k).map id
    rw [List.map_id]
    cases k with
    | second => simp [S₃, inE]
    | buffer | output => simp [S₃, S₁, S, mkState, inE]
    | «local» k => cases k <;> simp [S₃, S₁, S, mkState, inE]
  obtain ⟨R, r₄, hRa, hRf⟩ := runLe_embed (emitLabel s) (edge_ok s) hr hAg
  have hR : R = mkState P bits i j left d c (delimit (bitEncode (a, b')) ++ out) := by
    funext k
    cases k with
    | edge k =>
      have he : R (.edge k) = T k := (hRa k).trans (List.map_id _)
      rw [he]
      cases k with
      | second => exact hts
      | output => exact ho
      | buffer => exact htb
      | «local» k =>
        cases k <;> first | exact hta | exact hth | exact htt | exact htx | exact htO |
          exact htf _ (by decide) (by decide) (by decide) (by decide) (by decide)
    | prep k =>
      have hf := hRf (.prep k) (by intro l; simp [edgeEmb])
      cases k <;> simpa [S₃, S₁, S, mkState] using hf
    | code _ | row | col | left | dist | nextV | tmp | t1 | t2 | buffer =>
      rw [hRf _ (by intro l; simp [edgeEmb])]
      simp [S₃, S₁, S, mkState]
  refine ⟨w, (((r₁.trans r₂).le le_rfl |>.trans r₃).trans (hR ▸ r₄)).mono ?_⟩
  dsimp only [b']
  split_ifs <;> omega

private def rowRes (i : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ × List Bool
  | _, [], c, out => (c, out)
  | j, false :: bs, c, out => rowRes i (j + 1) bs c out
  | j, true :: bs, c, out =>
    rowRes i (j + 1) bs (c + 1)
      (delimit (bitEncode (i, c)) ++ delimit (bitEncode (j, c)) ++ out)

private theorem rowRes_eq (i j c : ℕ) (bs out : List Bool) :
    let ps := markedEdges ((List.range' j bs.length).map (i, ·)) bs
    rowRes i j bs c out = (c + ps.length, bitEncode (subdivEdges c ps) ++ out) := by
  induction bs generalizing j c out with
  | nil => simp [rowRes, markedEdges, subdivEdges, DenseSAT.Converter.bitEncode_eq_flatMap]
  | cons b bs ih =>
    cases b with
    | false =>
      have hm : markedEdges ((List.range' j (false :: bs).length).map (i, ·)) (false :: bs) =
          markedEdges ((List.range' (j + 1) bs.length).map (i, ·)) bs := by
        simp [List.range'_succ, markedEdges]
      dsimp only
      rw [hm, rowRes]
      exact ih (j + 1) c out
    | true =>
      have hm : markedEdges ((List.range' j (true :: bs).length).map (i, ·)) (true :: bs) =
          (i, j) :: markedEdges ((List.range' (j + 1) bs.length).map (i, ·)) bs := by
        simp [List.range'_succ, markedEdges]
      dsimp only
      rw [hm, rowRes, ih (j + 1) (c + 1)
        (delimit (bitEncode (i, c)) ++ delimit (bitEncode (j, c)) ++ out)]
      simp only [List.length_cons, subdivEdges, DenseSAT.Converter.bitEncode_eq_flatMap,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc]
      exact Prod.ext (by omega) rfl

private theorem row_run (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (i j c : ℕ) (bs rest out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (bs.length * (1500 * (i + j + 2 * c + 3 * bs.length) + 2700) + 1)
      ⟨some .rowHead, v, mkState P (bs ++ rest) i j bs.length (j + bs.length - (i + 1)) c out⟩
      ⟨some .rowReset, w, mkState P rest i (j + bs.length) 0 (j + bs.length - (i + 1))
        (rowRes i j bs c out).1 (rowRes i j bs c out).2⟩ := by
  induction bs generalizing j c out v with
  | nil =>
    refine ⟨Flag.tag false, ?_⟩
    exact (decr_run_zero (M := prog) (self := .rowHead) rfl v
      (S := mkState P rest i j 0 (j - (i + 1)) c out) rfl).le (by simp)
  | cons b bs ih =>
    set d := j + (b :: bs).length - (i + 1)
    have hd : d = (j + 1) + bs.length - (i + 1) := by dsimp [d]; omega
    have r₁ : Run prog 1
        ⟨some .rowHead, v, mkState P (b :: (bs ++ rest)) i j (bs.length + 1) d c out⟩
        ⟨some .rowBit, true, mkState P (b :: (bs ++ rest)) i j bs.length d c out⟩ := by
      rw [← mkState_update_left P (b :: (bs ++ rest)) out i j (bs.length + 1) bs.length d c]
      exact decr_run_cnt (M := prog) (self := .rowHead) rfl v rfl
    have r₂ : Run prog 1
        ⟨some .rowBit, true, mkState P (b :: (bs ++ rest)) i j bs.length d c out⟩
        ⟨some (if b then .cpA1 .subJ else .rowNext), b,
          mkState P (bs ++ rest) i j bs.length d c out⟩ := by
      have hu := mkState_update_matrix P (b :: (bs ++ rest)) (bs ++ rest) out i j bs.length d c
      apply Run.single
      cases b <;> simp only [prog, TM2.stepAux, mkState, List.head?_cons, Option.getD_some,
        List.tail_cons, id_eq, Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true, hu]
    let c' := if b then c + 1 else c
    let out' := if b then delimit (bitEncode (i, c)) ++ delimit (bitEncode (j, c)) ++ out else out
    obtain ⟨w₁, r₃⟩ : ∃ w₁, RunLe prog (718 * (j + c + 1) + 718 * (i + c + 1) + 1251)
        ⟨some (if b then .cpA1 .subJ else .rowNext), b,
          mkState P (bs ++ rest) i j bs.length d c out⟩
        ⟨some .rowNext, w₁, mkState P (bs ++ rest) i j bs.length d c' out'⟩ := by
      cases b with
      | false => exact ⟨false, RunLe.refl _ _⟩
      | true =>
        obtain ⟨wa, ra⟩ := site_run .subJ P (bs ++ rest) i j bs.length d c out true j c rfl rfl
        obtain ⟨wb, rb⟩ := site_run .subI P (bs ++ rest) i j bs.length d c
          (delimit (bitEncode (j, c)) ++ out) wa i c rfl rfl
        have rc : Run prog 1
            ⟨some .incC, wb, mkState P (bs ++ rest) i j bs.length d c
              (delimit (bitEncode (i, c)) ++ (delimit (bitEncode (j, c)) ++ out))⟩
            ⟨some .rowNext, wb, mkState P (bs ++ rest) i j bs.length d (c + 1) out'⟩ := by
          have hout' :
              delimit (bitEncode (i, c)) ++ (delimit (bitEncode (j, c)) ++ out) = out' := by
            simp [out', List.append_assoc]
          rw [hout', ← mkState_update_nextV P (bs ++ rest) out' i j bs.length d c (c + 1)]
          exact incr_run_cnt (M := prog) (self := .incC) rfl wb rfl
        exact ⟨wb, ((ra.trans rb).trans (rc.le le_rfl)).mono (by omega)⟩
    have r₄ : Run prog 1
        ⟨some .rowNext, w₁, mkState P (bs ++ rest) i j bs.length d c' out'⟩
        ⟨some .rowHead, w₁, mkState P (bs ++ rest) i (j + 1) bs.length d c' out'⟩ := by
      rw [← mkState_update_col P (bs ++ rest) out' i j (j + 1) bs.length d c']
      exact incr_run_cnt (M := prog) (self := .rowNext) rfl w₁ rfl
    obtain ⟨w₂, r₅⟩ := ih (j + 1) c' out' w₁
    rw [← hd] at r₅
    have heq_j : j + 1 + bs.length = j + (b :: bs).length := by simp; omega
    have hres : rowRes i (j + 1) bs c' out' = rowRes i j (b :: bs) c out := by
      cases b <;> rfl
    rw [heq_j, hres] at r₅
    refine ⟨w₂, (((((r₁.trans r₂).le le_rfl).trans r₃).trans (r₄.le le_rfl)).trans r₅).mono ?_⟩
    have hc' : c' ≤ c + 1 := by dsimp [c']; split_ifs <;> omega
    have hstep_le :
        1500 * (i + (j + 1) + 2 * c' + 3 * bs.length) + 2700 ≤
        1500 * (i + j + 2 * c + 3 * (b :: bs).length) + 2700 := by
      simp only [List.length_cons]
      omega
    have hmul := Nat.mul_le_mul_left bs.length hstep_le
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hmul ⊢
    omega

private def walkRes (n : ℕ) : ℕ → List Bool → ℕ → List Bool → ℕ × List Bool
  | 0, _, c, out => (c, out)
  | i + 1, bits, c, out =>
    let d := n - (i + 1)
    let r := rowRes i (i + 1) (bits.take d) c out
    walkRes n i (bits.drop d) r.1 r.2

private theorem walkRes_eq (n i c : ℕ) (bits out : List Bool)
    (h : bits.length = (CliqueWalk.revPairsPrefix n i).length) :
    let ps := markedEdges (CliqueWalk.revPairsPrefix n i) bits
    walkRes n i bits c out = (c + ps.length, bitEncode (subdivEdges c ps) ++ out) := by
  induction i generalizing bits c out with
  | zero => simp [walkRes, CliqueWalk.revPairsPrefix, markedEdges, subdivEdges,
      DenseSAT.Converter.bitEncode_eq_flatMap]
  | succ i ih =>
    let d := n - (i + 1)
    have hlen : bits.length = d + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix, d] using h
    have htake : (bits.take d).length = d := by simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (CliqueWalk.revPairsPrefix n i).length := by simp [hlen]
    let rowP := (List.range' (i + 1) d).map (i, ·)
    let ps₁ := markedEdges rowP (bits.take d)
    let ps₂ := markedEdges (CliqueWalk.revPairsPrefix n i) (bits.drop d)
    have hrow : rowRes i (i + 1) (bits.take d) c out =
        (c + ps₁.length, bitEncode (subdivEdges c ps₁) ++ out) := by
      simpa [ps₁, rowP, htake] using rowRes_eq i (i + 1) c (bits.take d) out
    have hsplit : markedEdges (CliqueWalk.revPairsPrefix n (i + 1)) bits = ps₁ ++ ps₂ := by
      have hzip : (rowP ++ CliqueWalk.revPairsPrefix n i).zip (bits.take d ++ bits.drop d) =
          rowP.zip (bits.take d) ++ (CliqueWalk.revPairsPrefix n i).zip (bits.drop d) :=
        List.zip_append (by simp [rowP, htake])
      change markedEdges (rowP ++ CliqueWalk.revPairsPrefix n i) bits = _
      rw [← List.take_append_drop d bits, markedEdges, hzip, List.filterMap_append]
      rfl
    change walkRes n i (bits.drop d) (rowRes i (i + 1) (bits.take d) c out).1
      (rowRes i (i + 1) (bits.take d) c out).2 = _
    rw [hrow, ih (c := c + ps₁.length) (bits.drop d) (bitEncode (subdivEdges c ps₁) ++ out) hdrop,
      hsplit, List.length_append, subdivEdges_append, Nat.add_assoc]
    simp only [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
    rfl

private theorem walk_run (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (n i c : ℕ) (hi : i ≤ n) (bits out : List Bool) (v : Bool)
    (h : bits.length = (CliqueWalk.revPairsPrefix n i).length) :
    ∃ w, RunLe prog
        (i * (n * (1500 * (3 * n + 2 * (c + bits.length)) + 2700) + (6 * n + 10)) + 1)
      ⟨some .walkHead, v, mkState P bits i 0 0 (n - i) c out⟩
      ⟨some .starInit1, w, mkState P [] 0 0 0 n
        (walkRes n i bits c out).1 (walkRes n i bits c out).2⟩ := by
  induction i generalizing bits c out v with
  | zero =>
    obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero h
    refine ⟨Flag.tag false, ?_⟩
    exact (decr_run_zero (M := prog) (self := .walkHead) rfl v
      (S := mkState P [] 0 0 0 n c out) rfl).le (by simp)
  | succ i ih =>
    let d := n - (i + 1)
    have hlen : bits.length = d + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix, d] using h
    have htake : (bits.take d).length = d := by simp [Nat.min_eq_left (by omega : d ≤ bits.length)]
    have hdrop : (bits.drop d).length = (CliqueWalk.revPairsPrefix n i).length := by simp [hlen]
    have r₁ : Run prog 1
        ⟨some .walkHead, v, mkState P bits (i + 1) 0 0 d c out⟩
        ⟨some .cpJ, true, mkState P bits i 0 0 d c out⟩ := by
      rw [← mkState_update_row P bits out (i + 1) i 0 0 d c]
      exact decr_run_cnt (M := prog) (self := .walkHead) rfl v rfl
    have r₂ : Run prog (2 * i + 2)
        ⟨some .cpJ, true, mkState P bits i 0 0 d c out⟩
        ⟨some .incJ, false, mkState P bits i i 0 d c out⟩ := by
      rw [← mkState_update_col P bits out i 0 i 0 d c]
      exact copy_run (M := prog) (l₁ := .cpJ) (l₂ := .restJ) (next := .incJ)
        rfl rfl (by decide) (by decide) (by decide) i 0 true _ rfl rfl rfl
    have r₃ : Run prog 1
        ⟨some .incJ, false, mkState P bits i i 0 d c out⟩
        ⟨some .cpD, false, mkState P bits i (i + 1) 0 d c out⟩ := by
      rw [← mkState_update_col P bits out i i (i + 1) 0 d c]
      exact incr_run_cnt (M := prog) (self := .incJ) rfl false rfl
    have r₄ : Run prog (2 * d + 2)
        ⟨some .cpD, false, mkState P bits i (i + 1) 0 d c out⟩
        ⟨some .rowHead, false, mkState P bits i (i + 1) d d c out⟩ := by
      rw [← mkState_update_left P bits out i (i + 1) 0 d d c]
      exact copy_run (M := prog) (l₁ := .cpD) (l₂ := .restD) (next := .rowHead)
        rfl rfl (by decide) (by decide) (by decide) d 0 false _ rfl rfl rfl
    obtain ⟨w₁, r₅⟩ := row_run P i (i + 1) c (bits.take d) (bits.drop d) out false
    rw [List.take_append_drop, htake, show i + 1 + d - (i + 1) = d by omega] at r₅
    set r := rowRes i (i + 1) (bits.take d) c out
    have hr_c : r.1 ≤ c + d := by
      have heq := rowRes_eq i (i + 1) c (bits.take d) out
      dsimp only at heq
      rw [show r = rowRes i (i + 1) (bits.take d) c out from rfl, heq]
      have hml : (markedEdges ((List.range' (i + 1) (bits.take d).length).map (i, ·))
          (bits.take d)).length ≤ d := by
        unfold markedEdges
        exact (List.length_filterMap_le _ _).trans (by simp [htake])
      omega
    have r₆ : Run prog (i + 1 + d + 1)
        ⟨some .rowReset, w₁, mkState P (bits.drop d) i (i + 1 + d) 0 d r.1 r.2⟩
        ⟨some .incD, false, mkState P (bits.drop d) i 0 0 d r.1 r.2⟩ := by
      have hxu := xfer_run (M := prog) (self := .rowReset) rfl (by simp) (by simp) EmitSS.U
        (i + 1 + d) w₁ (mkState P (bits.drop d) i (i + 1 + d) 0 d r.1 r.2) rfl
      have hadd : addU ([] : List (Σ k, Γ k)) (i + 1 + d)
          (update (mkState P (bits.drop d) i (i + 1 + d) 0 d r.1 r.2) .col []) =
          mkState P (bits.drop d) i 0 0 d r.1 r.2 := by
        change update (mkState P (bits.drop d) i (i + 1 + d) 0 d r.1 r.2) .col (cnt EmitSS.U 0) = _
        exact mkState_update_col P (bits.drop d) r.2 i (i + 1 + d) 0 0 d r.1
      rw [hadd] at hxu
      exact hxu
    have r₇ : Run prog 1
        ⟨some .incD, false, mkState P (bits.drop d) i 0 0 d r.1 r.2⟩
        ⟨some .walkHead, false, mkState P (bits.drop d) i 0 0 (n - i) r.1 r.2⟩ := by
      have hd1 : d + 1 = n - i := by dsimp [d]; omega
      rw [← hd1, ← mkState_update_dist P (bits.drop d) r.2 i 0 0 d (d + 1) r.1]
      exact incr_run_cnt (M := prog) (self := .incD) rfl false rfl
    obtain ⟨w₂, r₈⟩ := ih r.1 (by omega) (bits.drop d) r.2 false hdrop
    have hstep : RunLe prog
        ((d * (1500 * (i + (i + 1) + 2 * c + 3 * d) + 2700) + 1) + (3 * i + 3 * d + 9))
        ⟨some .walkHead, v, mkState P bits (i + 1) 0 0 d c out⟩
        ⟨some .walkHead, false, mkState P (bits.drop d) i 0 0 (n - i) r.1 r.2⟩ :=
      ((((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl).trans r₅).trans
        ((r₆.trans r₇).le le_rfl)).mono (by omega)
    refine ⟨w₂, (hstep.trans r₈).mono ?_⟩
    set B := n * (1500 * (3 * n + 2 * (c + bits.length)) + 2700) + (6 * n + 10)
    have hB : B = n * (1500 * (3 * n + 2 * (c + bits.length)) + 2700) + (6 * n + 10) := rfl
    have h_inner1 : d * (1500 * (i + (i + 1) + 2 * c + 3 * d) + 2700) ≤
        n * (1500 * (3 * n + 2 * (c + bits.length)) + 2700) := by
      have hd_le : d ≤ n := by omega
      have harg : i + (i + 1) + 2 * c + 3 * d ≤ 3 * n + 2 * (c + bits.length) := by
        dsimp [d] at *; omega
      exact Nat.mul_le_mul hd_le (by omega)
    have h_inner2 : r.1 + (bits.drop d).length ≤ c + bits.length := by
      rw [hdrop, hlen]; omega
    have h_tail : i * (n * (1500 * (3 * n + 2 * (r.1 + (bits.drop d).length)) + 2700) +
        (6 * n + 10)) ≤ i * B :=
      Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _)
    have hlin : 3 * i + 3 * d + 10 ≤ 6 * n + 10 := by dsimp [d]; omega
    have hsucc : (i + 1) * B = i * B + B := by rw [Nat.add_mul, Nat.one_mul]
    rw [hsucc]
    linarith

private theorem star_run (P : (k : CliquePrepare.K) → List (CliquePrepare.Γ k))
    (n : ℕ) (hPn : P .n = cnt EmitSS.U n) (m c : ℕ) (hm : m ≤ n) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (m * (718 * (2 * n + 1) + 626) + 1)
      ⟨some .starHead, v, mkState P [] m 0 0 n c out⟩
      ⟨some (.cpA1 .pend), w, mkState P [] 0 0 0 n c
        (bitEncode ((List.range m).map (·, n)) ++ out)⟩ := by
  induction m generalizing out v with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    exact (decr_run_zero (M := prog) (self := .starHead) rfl v
      (S := mkState P [] 0 0 0 n c out) rfl).le (by simp)
  | succ m ih =>
    have r₁ : Run prog 1
        ⟨some .starHead, v, mkState P [] (m + 1) 0 0 n c out⟩
        ⟨some (.cpA1 .star), true, mkState P [] m 0 0 n c out⟩ := by
      rw [← mkState_update_row P [] out (m + 1) m 0 0 n c]
      exact decr_run_cnt (M := prog) (self := .starHead) rfl v rfl
    obtain ⟨w₁, r₂⟩ := site_run .star P [] m 0 0 n c out true m n rfl hPn
    obtain ⟨w₂, r₃⟩ := ih (by omega) (delimit (bitEncode (m, n)) ++ out) w₁
    have hout : bitEncode ((List.range m).map (·, n)) ++ (delimit (bitEncode (m, n)) ++ out) =
        bitEncode ((List.range (m + 1)).map (·, n)) ++ out := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      simp [DenseSAT.Converter.bitEncode_eq_flatMap, List.append_assoc]
    rw [hout] at r₃
    refine ⟨w₂, (((r₁.le le_rfl).trans r₂).trans r₃).mono ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def localCode (isN : Bool) (S : (k : K) → List (Γ k)) (s : EmitSS.K) :
    List (EmitSS.Γ s) := (S ((codeEmb isN).e s)).map ((codeEmb isN).ι s).symm

private theorem embed_num (isN : Bool) (m : ℕ) (out : List Bool) (v : Bool)
    (S : (k : K) → List (Γ k)) (hm : localCode isN S .A = cnt EmitSS.U m)
    (hX : S (.code .X) = []) (hH : S (.code .H) = []) (hT : S (.code .T) = [])
    (hO : S (.code .O) = out) :
    ∃ w T, RunLe prog (710 * m + 306) ⟨some (.code isN (.emit .hv)), v, S⟩
      ⟨some (codeLabel isN .done), w, T⟩ ∧
      T (.code .O) = (if isN then delimit (encodeNat m) else encodeNat m) ++ out ∧
      T (.code .X) = [] ∧ T (.code .H) = [] ∧ T (.code .T) = [] ∧
      Frame (codeEmb isN) S T := by
  have ha : Agree (codeEmb isN) (localCode isN S) S := fun s => by
    simp [localCode, List.map_map, Function.comp_def]
  have hl (s : EmitSS.K) (hs : s ≠ .A) : localCode isN S s = S (.code s) := by
    cases s <;> cases isN <;> first | contradiction | exact List.map_id _
  have hraw : ∃ w U, RunLe (UnaryNat.prog isN) (710 * m + 306)
      ⟨some (.emit .hv), v, localCode isN S⟩ ⟨some .done, w, U⟩ ∧
      U .O = (if isN then delimit (encodeNat m) else encodeNat m) ++ out ∧
      U .X = [] ∧ U .H = [] ∧ U .T = [] := by
    cases isN with
    | false =>
      obtain ⟨w, U, hr, huo, -, huh, hut, hux, -⟩ := UnaryNat.run_raw m out v _ hm
        ((hl .H (by decide)).trans hH) ((hl .T (by decide)).trans hT)
        ((hl .O (by decide)).trans hO) ((hl .X (by decide)).trans hX)
      exact ⟨w, U, hr, huo, hux, huh, hut⟩
    | true =>
      obtain ⟨U, hr, huo, -, huh, hut, hf⟩ := UnaryNat.run_framed m out v _ hm
        ((hl .H (by decide)).trans hH) ((hl .T (by decide)).trans hT)
        ((hl .O (by decide)).trans hO)
      exact ⟨false, U, hr.mono (by omega), huo,
        (hf .X (by decide) (by decide) (by decide) (by decide)).trans
          ((hl .X (by decide)).trans hX), huh, hut⟩
  obtain ⟨w, U, hr, huo, hux, huh, hut⟩ := hraw
  obtain ⟨T, hrun, hac, hf⟩ := runLe_embed (codeLabel isN) (code_ok isN) hr ha
  have hout (s : EmitSS.K) (hs : s ≠ .A) : T (.code s) = U s := by
    have ha' := hac s
    cases s <;> cases isN <;> first | contradiction | exact ha'.trans (List.map_id _)
  exact ⟨w, T, hrun, (hout .O (by decide)).trans huo,
    (hout .X (by decide)).trans hux, (hout .H (by decide)).trans huh,
    (hout .T (by decide)).trans hut, hf⟩

private theorem encodeEdgeList_bound (N : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≤ N ∧ e.2 ≤ N) :
    (bitEncode es).length ≤ es.length * (6 * N + 3) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (by simp)
    have h1 := (EmitSS.encodeNat_length_le e.1).trans he.1
    have h2 := (EmitSS.encodeNat_length_le e.2).trans he.2
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have he_len :
        (bitEncode e).length = 2 * (encodeNat e.1).length + (encodeNat e.2).length + 1 := by
      change (delimit (encodeNat e.1) ++ encodeNat e.2).length = _
      rw [List.length_append, length_delimit]
      omega
    rw [DenseSAT.Converter.bitEncode_cons, List.length_append, length_delimit, he_len,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def init (x : List Bool) : (k : K) → List (Γ k)
  | .prep p => CliquePrepare.init x p
  | _ => []

private theorem bounded_total (x : List Bool) (v : Bool) :
    ∃ w T, RunLe prog (30000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), v, init x⟩ ⟨some .done, w, T⟩ ∧ T (.code .O) = vcToDomBip x := by
  let L := x.length
  obtain ⟨w₁, P, rp, hp⟩ := CliquePrepare.run x v
  obtain ⟨S₁, r₁, a₁, f₁⟩ := runLe_embed prepLabel prep_ok rp (S' := init x)
    (fun k => (List.map_id _).symm)
  cases hparse : CliquePrepare.parse x with
  | none =>
    have hOut : vcToDomBip x = [] := by
      unfold CliquePrepare.parse at hparse
      unfold vcToDomBip
      cases hd : decodeKG x with
      | none => rfl
      | some q =>
        obtain ⟨k, n, bits⟩ := q
        by_cases hlen : bits.length = (pairs n).length
        · simp [hd, hlen] at hparse
        · simp [hlen]
    simp only [hparse, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, prepLabel] at r₁
    have hpows : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    refine ⟨w₁, S₁, r₁.mono (Nat.mul_le_mul (by decide) hpows), ?_⟩
    rw [f₁ _ (by intro s; simp [prepEmb]), hOut]; rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hparse' : decodeKG x = some (k, n, bits) ∧ bits.length = (pairs n).length := by
      unfold CliquePrepare.parse at hparse
      exact (Option.filter_eq_some_iff.mp hparse).imp_right (by simp)
    obtain ⟨hd, hbits⟩ := hparse'
    have hx := decodeKG_eq_some_iff.mp hd
    have hlen : L = k + n + bits.length + 2 := by
      dsimp [L]; rw [hx]; simp [encodeKG]; omega
    obtain ⟨hkP, hnP, -, hmatP⟩ := hp k n bits hparse
    simp only [hparse, Option.isSome_some, ↓reduceIte, prepLabel] at r₁
    have hS₁ : S₁ = mkState P bits.reverse 0 0 0 0 0 [] := by
      funext s
      cases s with
      | prep s =>
        have ha := (a₁ s).trans (List.map_id _)
        cases s with
        | matrix => exact ha.trans hmatP
        | _ => exact ha
      | edge s =>
        have hf := f₁ (.edge s) (by intro t; simp [prepEmb])
        cases s <;> exact hf
      | _ => exact f₁ _ (by intro t; simp [prepEmb])
    rw [hS₁] at r₁
    have r₂ := cmp_run (M := prog) (self := .cmpKN) (r := Lab.cmpKN1) (rB := Lab.cmpKN2)
      (out := fun o => if o = .gt then .done else .initI1) rfl (fun _ => rfl) (fun _ => rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      k n w₁ (mkState P bits.reverse 0 0 0 0 0 []) hkP hnP rfl rfl
    by_cases hkn : k ≤ n
    · have hcmp : (if compare k n = .gt then Lab.done else Lab.initI1) = Lab.initI1 := by
        have hne : compare k n ≠ .gt := by
          intro hgt
          exact hkn.not_gt (Nat.compare_eq_gt.mp hgt)
        simp [hne]
      rw [hcmp] at r₂
      have r₃a : Run prog (2 * n + 2)
          ⟨some .initI1, false, mkState P bits.reverse 0 0 0 0 0 []⟩
          ⟨some .initC01, false, mkState P bits.reverse n 0 0 0 0 []⟩ := by
        rw [← mkState_update_row P bits.reverse [] 0 n 0 0 0 0]
        exact copy_run (M := prog) (l₁ := .initI1) (l₂ := .initI2) (next := .initC01)
          rfl rfl (by decide) (by decide) (by decide) n 0 false _ hnP rfl rfl
      have r₃b : Run prog (2 * n + 2)
          ⟨some .initC01, false, mkState P bits.reverse n 0 0 0 0 []⟩
          ⟨some .initC1, false, mkState P bits.reverse n 0 0 0 n []⟩ := by
        rw [← mkState_update_nextV P bits.reverse [] n 0 0 0 0 n]
        exact copy_run (M := prog) (l₁ := .initC01) (l₂ := .initC02) (next := .initC1)
          rfl rfl (by decide) (by decide) (by decide) n 0 false _ hnP rfl rfl
      have r₃c : Run prog 1
          ⟨some .initC1, false, mkState P bits.reverse n 0 0 0 n []⟩
          ⟨some .initC2, false, mkState P bits.reverse n 0 0 0 (n + 1) []⟩ := by
        rw [← mkState_update_nextV P bits.reverse [] n 0 0 0 n (n + 1)]
        exact incr_run_cnt (M := prog) (self := .initC1) rfl false rfl
      have r₃d : Run prog 1
          ⟨some .initC2, false, mkState P bits.reverse n 0 0 0 (n + 1) []⟩
          ⟨some .walkHead, false, mkState P bits.reverse n 0 0 0 (n + 2) []⟩ := by
        rw [← mkState_update_nextV P bits.reverse [] n 0 0 0 (n + 1) (n + 2)]
        exact incr_run_cnt (M := prog) (self := .initC2) rfl false rfl
      have hrev : bits.reverse.length = (CliqueWalk.revPairsPrefix n n).length := by
        simpa [CliqueWalk.revPairs_eq] using hbits
      obtain ⟨w₄, r₄⟩ := walk_run P n n (n + 2) le_rfl bits.reverse [] false hrev
      rw [Nat.sub_self] at r₄
      have hwalk_eq := walkRes_eq n n (n + 2) bits.reverse [] hrev
      dsimp only at hwalk_eq
      change walkRes n n bits.reverse (n + 2) [] =
        (n + 2 + (revEdges n bits).length, bitEncode (subdivEdges (n + 2) (revEdges n bits)) ++ [])
        at hwalk_eq
      rw [hwalk_eq, List.append_nil] at r₄
      set N := n + 2 + (revEdges n bits).length
      set subOut := bitEncode (subdivEdges (n + 2) (revEdges n bits))
      have r₅a : Run prog (2 * n + 2)
          ⟨some .starInit1, w₄, mkState P [] 0 0 0 n N subOut⟩
          ⟨some .starHead, false, mkState P [] n 0 0 n N subOut⟩ := by
        rw [← mkState_update_row P [] subOut 0 n 0 0 n N]
        exact copy_run (M := prog) (l₁ := .starInit1) (l₂ := .starInit2) (next := .starHead)
          rfl rfl (by decide) (by decide) (by decide) n 0 w₄ _ hnP rfl rfl
      obtain ⟨w₅, r₅b⟩ := star_run P n hnP n N le_rfl subOut false
      obtain ⟨w₆, r₆⟩ := site_run .pend P [] 0 0 0 n N
        (bitEncode (starEdges n) ++ subOut) w₅ n n hnP hnP
      have hE_eq : delimit (bitEncode (n, n + 1)) ++ (bitEncode (starEdges n) ++ subOut) =
          bitEncode (bipEdges n (revEdges n bits)) := by
        simp [bipEdges, subOut, DenseSAT.Converter.bitEncode_eq_flatMap]
      simp only [↓reduceIte, hE_eq] at r₆
      set ed := bitEncode (bipEdges n (revEdges n bits))
      let S₆ := mkState P [] 0 0 0 n N ed
      let S₇ := update S₆ (.prep .sizeK) (cnt EmitSS.U (k + 1))
      have r₇ : Run prog 1 ⟨some .incK, w₆, S₆⟩ ⟨some (.code false (.emit .hv)), w₆, S₇⟩ := by
        have hu : update S₆ (.prep .sizeK) (EmitSS.U :: S₆ (.prep .sizeK)) = S₇ := by
          simp [S₇, S₆, mkState, hkP, cnt_succ]
        exact hu ▸ incr_run (M := prog) (self := .incK) rfl w₆ S₆
      obtain ⟨w₈, S₈, r₈, o₈, hx₈, hh₈, ht₈, f₈⟩ := embed_num false (k + 1) [] w₆ S₇
        (by
          change (S₇ (.prep .sizeK)).map id = cnt EmitSS.U (k + 1)
          simp [S₇])
        (by simp [S₇, S₆, mkState]) (by simp [S₇, S₆, mkState])
        (by simp [S₇, S₆, mkState]) (by simp [S₇, S₆, mkState])
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, codeLabel] at r₈ o₈
      have hE₈ : S₈ (.edge .output) = ed :=
        (f₈ _ (by intro s; cases s <;> decide)).trans (by simp [S₇, S₆, mkState])
      have hB₈ : S₈ .buffer = [] :=
        (f₈ _ (by intro s; cases s <;> decide)).trans (by simp [S₇, S₆, mkState])
      have hC₈ : S₈ .nextV = cnt EmitSS.U N :=
        (f₈ _ (by intro s; cases s <;> decide)).trans (by simp [S₇, S₆, mkState])
      obtain ⟨S₉, r₉a, -, hb₉, hf₉⟩ := emitFrame_run (M := prog) (self := .edges)
        (next := .unreverse) rfl (by decide) id (fun _ => rfl) ed [] w₈ S₈ rfl (by simpa using hE₈)
      have hb₉' : S₉ .buffer = (delimit ed).reverse := by simpa [hB₈] using hb₉
      obtain ⟨w₁₀, S₁₀, r₉b, -, ho₁₀, hf₁₀⟩ := moveB_run (M := prog) (self := .unreverse)
        (next := .code true (.emit .hv)) rfl (by decide)
        (delimit ed).reverse (delimit ed).reverse [] false S₉ (by simpa using hb₉') rfl rfl
      have ho₁₀' : S₁₀ (.code .O) = delimit ed ++ encodeNat (k + 1) := by
        rw [ho₁₀, hf₉ _ (by decide) (by decide), o₈]; simp
      have hpres : ∀ s : K, s ≠ .edge .output → s ≠ .buffer → s ≠ .code .O → S₁₀ s = S₈ s :=
        fun s h1 h2 h3 => (hf₁₀ s h2 h3).trans (hf₉ s h1 h2)
      obtain ⟨w₁₁, T, r₁₀, o₁₀, -, -, -, -⟩ := embed_num true N
        (delimit ed ++ encodeNat (k + 1)) w₁₀ S₁₀
        (by
          change (S₁₀ .nextV).map id = cnt EmitSS.U N
          rw [List.map_id, hpres .nextV (by decide) (by decide) (by decide), hC₈])
        ((hpres (.code .X) (by decide) (by decide) (by decide)).trans hx₈)
        ((hpres (.code .H) (by decide) (by decide) (by decide)).trans hh₈)
        ((hpres (.code .T) (by decide) (by decide) (by decide)).trans ht₈)
        ho₁₀'
      simp only [↓reduceIte, codeLabel] at r₁₀ o₁₀
      have hps_len : (revEdges n bits).length ≤ bits.length := by
        unfold revEdges markedEdges
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hN_le : N ≤ 2 * L + 2 := by dsimp [N]; omega
      have hed_len : ed.length ≤ (3 * L + 1) * (12 * L + 15) := by
        have hblen : (bipEdges n (revEdges n bits)).length ≤ 3 * L + 1 := by
          have hsub_len : ∀ c ps, (subdivEdges c ps).length = 2 * ps.length := by
            intro c ps
            induction ps generalizing c with
            | nil => rfl
            | cons e ps ih => obtain ⟨u, v⟩ := e; simp [subdivEdges, ih]; omega
          simp only [bipEdges, starEdges, List.length_cons, List.length_append, List.length_map,
            List.length_range, hsub_len]
          omega
        have hbd : ∀ e ∈ bipEdges n (revEdges n bits), e.1 ≤ N ∧ e.2 ≤ N := fun e he => by
          have hb := bipEdges_bounds (fun _ h => revEdges_bounds hbits h) he
          exact ⟨(hb.1.trans hb.2).le, hb.2.le⟩
        have h1 := encodeEdgeList_bound N (bipEdges n (revEdges n bits)) hbd
        exact h1.trans (Nat.mul_le_mul hblen (by omega))
      have hrun_all : RunLe prog (30000 * (L + 1) ^ 3)
          ⟨some (.prep .rk), v, init x⟩ ⟨some .done, w₁₁, T⟩ := by
        have ra := r₁.trans (r₂.le le_rfl)
        have rb := (((r₃a.trans r₃b).trans r₃c).trans r₃d).le le_rfl
        have rc := (r₅a.le le_rfl).trans r₅b
        have rd := (r₇.le le_rfl).trans r₈
        have re := (r₉a.trans r₉b).le (show (ed.length + 1) + ((delimit ed).reverse.length + 1) ≤
            3 * ed.length + 3 by rw [List.length_reverse, length_delimit]; omega)
        refine (((((((ra.trans rb).trans r₄).trans rc).trans r₆).trans rd).trans re).trans
          r₁₀).mono ?_
        have hwalk_le :
            n * (n * (1500 * (3 * n + 2 * (n + 2 + bits.reverse.length)) + 2700) + (6 * n + 10)) + 1
            ≤ L * (L * (1500 * (6 * L + 4) + 2700) + (6 * L + 10)) + 1 := by
          simp only [List.length_reverse]
          have h1 : 3 * n + 2 * (n + 2 + bits.length) ≤ 6 * L + 4 := by omega
          have h2 : n ≤ L := by omega
          gcongr
        have hstar_le : n * (718 * (2 * n + 1) + 626) + 1 ≤ L * (718 * (2 * L + 1) + 626) + 1 := by
          have : n ≤ L := by omega
          gcongr
        have hmin_le : min k n ≤ L := (Nat.min_le_left k n).trans (by omega)
        have hite_le : (if k = n then 0 else 1) ≤ 1 := by split_ifs <;> omega
        nlinarith [Nat.zero_le L]
      refine ⟨w₁₁, T, hrun_all, ?_⟩
      rw [vcToDomBip, hd]
      simp only [hbits, hkn, and_self, ↓reduceIte]
      change T (.code .O) = delimit (encodeNat N) ++ (delimit ed ++ encodeNat (k + 1))
      exact o₁₀
    · have hcmp : (if compare k n = .gt then Lab.done else Lab.initI1) = Lab.done := by
        have hgt : compare k n = .gt := Nat.compare_eq_gt.mpr (by omega)
        simp [hgt]
      rw [hcmp] at r₂
      refine ⟨false, mkState P bits.reverse 0 0 0 0 0 [], (r₁.trans (r₂.le le_rfl)).mono ?_, ?_⟩
      · have hmin_le : min k n ≤ L := (Nat.min_le_left k n).trans (by omega)
        have hite_le : (if k = n then 0 else 1) ≤ 1 := by split_ifs <;> omega
        nlinarith [Nat.zero_le L]
      · rw [vcToDomBip, hd]
        simp [hkn, mkState]

private noncomputable abbrev domBipComp : Host.Comp where
  K := K
  Γ := Γ
  finΓ := fun s => by
    rcases s with p | e | c | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases p <;> infer_instance
    · cases e with | «local» l => cases l <;> infer_instance | _ => infer_instance
    · cases c <;> infer_instance
    all_goals infer_instance
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

private theorem isPolyTime_vcToDomBip : IsPolyTime vcToDomBip := by
  refine Host.isPolyTime_reduction (c := domBipComp) (cX := K.prep .input) (cO := K.code .O)
    (gX := id) (start := Lab.prep .rk) (done := Lab.done) (Equiv.refl Bool)
    vcToDomBip (Polynomial.C 30000 * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨w, S, h, ho⟩ := bounded_total x false
  have hin : update (fun s : K => ([] : List (Γ s))) (K.prep .input) (x.map id) = init x := by
    funext s
    cases s with
    | prep s => cases s <;> simp [init, CliquePrepare.init]
    | _ => rfl
  change ∃ w S, RunLe prog ((Polynomial.C (30000 : ℕ) * (Polynomial.X + 1) ^ 3).eval x.length)
    ⟨some (Lab.prep .rk), false, update (fun s : K => ([] : List (Γ s))) (K.prep .input) (x.map id)⟩
    ⟨some Lab.done, w, S⟩ ∧ S (K.code .O) = (vcToDomBip x).map (Equiv.refl Bool).symm
  rw [hin]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    using (⟨w, S, h, ho⟩ : ∃ w S, RunLe prog (30000 * (x.length + 1) ^ 3)
      ⟨some (Lab.prep .rk), false, init x⟩ ⟨some Lab.done, w, S⟩ ∧ S (K.code .O) = vcToDomBip x)

private theorem vertexCoverDec_polyManyOneRed_dominatingSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec dominatingSetBipartiteDec :=
  ⟨vcToDomBip, isPolyTime_vcToDomBip, vertexCoverDec_eq_dominatingSetBipartiteDec⟩

/-- **SAT reduces to DOMINATING SET on bipartite graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1984). -/
public theorem satDec_polyManyOneRed_dominatingSetBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetBipartiteDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.PolyManyOneRed.trans
      Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
      (Cslib.Complexity.PolyManyOneRed.trans
        Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec
        Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec))
    vertexCoverDec_polyManyOneRed_dominatingSetBipartite

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
