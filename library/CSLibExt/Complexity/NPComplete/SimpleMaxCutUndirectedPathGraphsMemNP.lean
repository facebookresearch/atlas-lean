/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# SIMPLE MAX CUT for undirected path graphs belongs to NP

A certificate for an instance `(n, E, K)` is a tuple `(C, S, B, m, R, Q)`. The check `check` asks
that

* the GRAPH COLORING check `GraphColoring.Verification.ok` accepts the instance `(n, E, n)` with
  `C`. Every graph on `n` vertices is `n`-colorable, so this says that the edge list is simple;
* `0 < K`, the list `S` has `K` entries, all in `E`, and the GRAPH COLORING check accepts
  `(n, S, 2)` with `B`. The two color classes of the vertices are the sides of a cut that every
  edge of `S` crosses, and filtering `E` by membership in `S` gives at least `K` crossing edges in
  the order of `E`;
* there are `m` node records `(w, d, p)` of a host tree, with strictly increasing nodes `w` below
  `m`, so each node `0, …, m - 1` has one; the record `(w, d, p)` of each node `w ≠ 0` names a
  parent `p` whose own record has a depth below `d`. Joining each node `w ≠ 0` to its parent gives
  a tree (`isTree_of_parent`);
* the path records `(v, L)` have strictly increasing vertices `v` below `n`, and both endpoints of
  every edge have one. In each record `L` lists distinct nodes below `m`, each joined in the tree
  to the next, so they are the nodes of a path; and the vertices of two records are adjacent
  exactly when their lists share a node.

The vertex count `n` is binary, so only the endpoints of edges have path records. The other
vertices are isolated, and in `check_sound` each of them gets a new leaf of the tree as its path.
The definition `DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph` allows host trees of any
size, so the certificate needs a small one: by `exists_small_host`, an undirected path graph on
`k ≥ 1` vertices has a host tree with at most `4 k` nodes. A leaf that ends no path lies on no
path and can be deleted; a node of degree two that ends no path can be contracted into a
neighbour, since every path through it passes through both of its neighbours. When neither
applies, every node other than the at most `2 k` ends of the paths has degree at least three,
and the degree sum `2 (j - 1)` of a tree with `j` nodes gives `j ≤ 4 k - 2`. `check_complete`
applies this to the subgraph induced on the at most `2 |E|` endpoints of edges.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a well-formed feasible instance has a passing certificate of at most `3000 (|x| + 1)³`
  bits on an encoding `x`.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `verify_of_decode` relates it to
  `check`.
* `simpleMaxCutUndirectedPathGraphs_mem_NP`: SIMPLE MAX CUT for undirected path graphs belongs
  to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open MaximumLeafSpanningTree (ascending ascending_iff)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open UndirectedPathGraphHamiltonianCircuit (NRec PRec recOk treeAdj pathOk meets cellOk
  exists_small_host isTree_of_parent keys_of_ascending isChain_of_zip zip_of_isChain
  length_encode_nrec_le recOkRaw pathOkRaw rowRaw ascRaw_eq recOkRaw_eq pathOkRaw_eq rowRaw_eq
  decode_nrecSentinel decode_precSentinel polyRecOk polyPathOk polyRow)
open HamiltonianCircuitClawFree (Bits Edges adjacent adjacent_eq linked linked_iff polyAdjacent)
open GraphColoring.Verification (ok sound complete witness_length_le)

/-! ### The check on decoded instances -/

/-- A certificate `(C, S, B, m, R, Q)`: a GRAPH COLORING certificate `C` for the instance, the cut
edges `S` with a two-coloring certificate `B`, the number `m` of host-tree nodes, the node records
`R` and the path records `Q`. -/
private abbrev Certificate := Edges × Edges × Edges × ℕ × List NRec × List PRec

/-- Both endpoints of the edge `e` have path records in `Ps`. -/
private def ends (Ps : List PRec) (e : ℕ × ℕ) : Bool :=
  Ps.any (fun P => decide (P.1 = e.1)) && Ps.any (fun P => decide (P.1 = e.2))

/-- The check of a certificate against an instance `(n, E, K)`. -/
private def check (i : MaxCutInstance) (c : Certificate) : Bool :=
  let (n, es, K) := i
  let (C, S, B, m, R, Ps) := c
  ok n n es C && ok n 2 S B && decide (0 < K) && decide (S.length = K) &&
    S.all (fun e => decide (e ∈ es)) &&
    decide (R.length = m) && ascending (·.1) R (m, 0, 0) && R.all (recOk R) &&
    ascending (·.1) Ps (n, []) && Ps.all (pathOk m R) &&
    Ps.all (fun P => Ps.all (cellOk es P)) && es.all (ends Ps)

/-- A list of numbers below `m`, read in `Fin (m + n)`. -/
private def lift (m n : ℕ) (L : List ℕ) (h : ∀ a ∈ L, a < m) : List (Fin (m + n)) :=
  L.pmap (fun a ha => ⟨a, Nat.lt_of_lt_of_le ha (Nat.le_add_right m n)⟩) h

private theorem mem_lift {m n : ℕ} {L : List ℕ} (h : ∀ a ∈ L, a < m) (w : Fin (m + n)) :
    w ∈ lift m n L h ↔ w.val ∈ L := by
  simp only [lift, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hw
    exact ⟨w.val, hw, rfl⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a cut that at least `K`
edges cross. -/
private theorem check_sound {i : MaxCutInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ MaxCutFeasible i := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, S, B, m, R, Ps⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC, hB⟩, hK⟩, hl⟩, hsub⟩, hRlen⟩, hRasc⟩, hRok⟩, hPasc⟩, hPok⟩, hcell⟩,
    hends⟩ := h
  have hwf : MaxCut.WellFormed (n, es, K) := (sound hC).1
  refine ⟨⟨hwf, ?_, hK⟩, ?_⟩
  · -- The host tree: the records' tree on the nodes below `m`, and one leaf `m + v` for each
    -- vertex `v` without a path record.
    obtain ⟨hRkey, hRuniq, hRne, hRlt⟩ := keys_of_ascending hRasc hRlen
    have hm : 0 < m := by
      rw [← hRlen]
      exact List.length_pos_of_ne_nil hRne
    choose! ρ hρR hρkey using hRkey
    have hparent : ∀ j < m, j ≠ 0 → (ρ j).2.2 < m ∧ (ρ (ρ j).2.2).2.1 < (ρ j).2.1 := by
      intro j hj hj0
      have hok := hRok (ρ j) (hρR j hj)
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true] at hok
      rcases hok with h0 | ⟨σ, hσ, hσ₁, hσ₂⟩
      · exact absurd ((hρkey j hj).symm.trans h0) hj0
      · have hlt : (ρ j).2.2 < m := hσ₁ ▸ hRlt σ hσ
        refine ⟨hlt, ?_⟩
        rw [hRuniq _ (hρR _ hlt) _ hσ (by rw [hρkey _ hlt, hσ₁])]
        exact hσ₂
    let r : Fin (m + n) := ⟨0, by omega⟩
    let par : Fin (m + n) → Fin (m + n) := fun a =>
      if h : a.val < m ∧ (ρ a.val).2.2 < m then ⟨(ρ a.val).2.2, by omega⟩ else r
    let dep : Fin (m + n) → ℕ := fun a => if a.val < m then (ρ a.val).2.1 else (ρ 0).2.1 + 1
    have hdep : ∀ a, a ≠ r → dep (par a) < dep a := by
      intro a har
      have ha0 : a.val ≠ 0 := fun h => har (Fin.ext h)
      by_cases ham : a.val < m
      · obtain ⟨hlt, hd⟩ := hparent a.val ham ha0
        have hpa : par a = ⟨(ρ a.val).2.2, by omega⟩ := by
          simp only [par, ham, hlt, and_self, ↓reduceDIte]
        rw [hpa]
        simp only [dep, ham, hlt, ↓reduceIte]
        exact hd
      · have hpa : par a = r := by
          simp only [par, ham, false_and, ↓reduceDIte]
        rw [hpa]
        simp only [dep, ham, r, hm, ↓reduceIte]
        omega
    let T := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
    have hT : T.IsTree := isTree_of_parent r par dep hdep
    have hadj₁ : ∀ (a b : ℕ) (ha : a < m) (hb : b < m) (σ : NRec), σ ∈ R → σ.1 ≠ 0 → σ.1 = a →
        σ.2.2 = b → T.Adj ⟨a, by omega⟩ ⟨b, by omega⟩ := by
      intro a b ha hb σ hσ hσ0 hσa hσb
      have har : (⟨a, by omega⟩ : Fin (m + n)) ≠ r := fun h =>
        hσ0 (by rw [hσa]; exact congrArg Fin.val h)
      have hσeq : ρ a = σ := hRuniq _ (hρR a ha) _ hσ (by rw [hρkey a ha, hσa])
      have hpa : par ⟨a, by omega⟩ = ⟨b, by omega⟩ := by
        simp only [par, ha, hσeq, hσb, hb, and_self, ↓reduceDIte]
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => ?_, Or.inl ⟨har, hpa⟩⟩
      have := hdep _ har
      rw [hpa, ← hab] at this
      exact lt_irrefl _ this
    have hadj : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), treeAdj R a b = true →
        T.Adj ⟨a, by omega⟩ ⟨b, by omega⟩ := by
      intro a b ha hb h
      simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true] at h
      obtain ⟨σ, hσ, hσ0, (⟨hσa, hσb⟩ | ⟨hσb, hσa⟩)⟩ := h
      · exact hadj₁ a b ha hb σ hσ hσ0 hσa hσb
      · exact (hadj₁ b a hb ha σ hσ hσ0 hσb hσa).symm
    -- The paths of the vertices with records.
    have hrowlt : ∀ P ∈ Ps, ∀ a ∈ P.2, a < m := fun P hP => by
      have hok := hPok P hP
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      exact hok.1.2
    have hrowL : ∀ P ∈ Ps, ∃ L : List (Fin (m + n)), L ≠ [] ∧ L.IsChain T.Adj ∧ L.Nodup ∧
        ∀ w : Fin (m + n), w ∈ L ↔ w.val ∈ P.2 := by
      intro P hP
      have hok := hPok P hP
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hok
      obtain ⟨⟨hnd, hlt⟩, hlen, hch⟩ := hok
      have hne : P.2 ≠ [] := by
        intro h
        rw [h] at hlen
        simp at hlen
      refine ⟨lift m n P.2 hlt, by simp [lift, hne], ?_, hnd.pmap fun a b _ _ h => Fin.mk.inj h,
        mem_lift hlt⟩
      exact List.isChain_pmap_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true)
        (fun a b ha hb hab => hadj a b ha hb (hab.resolve_left (ne_of_lt hb)))
        (isChain_of_zip hne fun q hq => hch q hq) hlt
    -- A vertex without a record lies on no edge.
    have hnoRow : ∀ v u : Fin n, (∀ P ∈ Ps, P.1 ≠ v.val) → ¬ (edgeGraph n es).Adj v u := by
      intro v u hv huv
      rcases huv.2 with he | he
      · have := hends _ he
        simp only [ends, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
        obtain ⟨P, hP, hPv⟩ := this.1
        exact hv P hP hPv
      · have := hends _ he
        simp only [ends, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
        obtain ⟨P, hP, hPv⟩ := this.2
        exact hv P hP hPv
    have hdata : ∀ v : Fin n, ∃ L : List (Fin (m + n)), L ≠ [] ∧ L.IsChain T.Adj ∧ L.Nodup ∧
        ((∃ P ∈ Ps, P.1 = v.val ∧ ∀ w : Fin (m + n), w ∈ L ↔ w.val ∈ P.2) ∨
          ((∀ P ∈ Ps, P.1 ≠ v.val) ∧ L = [⟨m + v.val, by omega⟩])) := by
      intro v
      by_cases hv : ∃ P ∈ Ps, P.1 = v.val
      · obtain ⟨P, hP, hPv⟩ := hv
        obtain ⟨L, h₁, h₂, h₃, h₄⟩ := hrowL P hP
        exact ⟨L, h₁, h₂, h₃, Or.inl ⟨P, hP, hPv, h₄⟩⟩
      · push Not at hv
        exact ⟨[⟨m + v.val, by omega⟩], List.cons_ne_nil _ _, .singleton _,
          List.nodup_singleton _, Or.inr ⟨hv, rfl⟩⟩
    choose L hLne hLchain hLnd hL using hdata
    have hleaf : ∀ (v : Fin n) (P : PRec), P ∈ Ps → ∀ w : Fin (m + n), w ∈ L v → w.val ∈ P.2 →
        (∀ Q ∈ Ps, Q.1 ≠ v.val) → False := by
      intro v P hP w hw hwP hv
      rcases hL v with ⟨Q, hQ, hQv, -⟩ | ⟨-, hLv⟩
      · exact hv Q hQ hQv
      · rw [hLv, List.mem_singleton] at hw
        have h₁ := hrowlt P hP _ hwP
        rw [hw] at h₁
        simp only at h₁
        omega
    refine ⟨m + n, T, hT, fun v => (L v).toFinset, fun v => ⟨_, _,
      SimpleGraph.Walk.ofSupport (L v) (hLne v) (hLchain v), ?_, ?_⟩, fun u v huv => ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
      exact hLnd v
    · rw [SimpleGraph.Walk.support_ofSupport]
    · simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset]
      rcases hL u with ⟨P, hP, hPu, hu⟩ | ⟨hu, hLu⟩ <;>
        rcases hL v with ⟨Q, hQ, hQv, hv⟩ | ⟨hv, hLv⟩
      · have hPQ : P.1 ≠ Q.1 := by
          rw [hPu, hQv]
          exact fun h => huv (Fin.ext h)
        have hc := hcell P hP Q hQ
        simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        have hlm : linked es u.val v.val = meets P.2 Q.2 := by
          rw [← hPu, ← hQv]
          exact hc.resolve_left hPQ
        have hadjm : (edgeGraph n es).Adj u v ↔ meets P.2 Q.2 = true := by
          rw [← hlm]
          exact linked_iff.symm
        rw [hadjm]
        simp only [meets, List.any_eq_true, List.contains_iff_mem, hu, hv]
        constructor
        · rintro ⟨a, ha, hb⟩
          exact ⟨⟨a, by have := hrowlt P hP a ha; omega⟩, ha, hb⟩
        · rintro ⟨w, hw, hw'⟩
          exact ⟨w.val, hw, hw'⟩
      · refine iff_of_false (fun h => hnoRow v u hv h.symm) ?_
        rintro ⟨w, hw, hw'⟩
        exact hleaf v P hP w hw' ((hu w).1 hw) hv
      · refine iff_of_false (hnoRow u v hu) ?_
        rintro ⟨w, hw, hw'⟩
        exact hleaf u Q hQ w hw ((hv w).1 hw') hu
      · refine iff_of_false (hnoRow u v hu) ?_
        rintro ⟨w, hw, hw'⟩
        rw [hLu, List.mem_singleton] at hw
        rw [hLv, List.mem_singleton] at hw'
        have := congrArg Fin.val (hw.symm.trans hw')
        simp only at this
        exact huv (Fin.ext (by omega))
  · -- The cut: one color class of the two-coloring of the cut edges.
    obtain ⟨hSw, ⟨col⟩⟩ := sound hB
    let side : Finset ℕ := (Finset.univ.filter fun v : Fin n => col v = 0).image Fin.val
    have hside (v : Fin n) : v.val ∈ side ↔ col v = 0 := by
      simp [side, ← Fin.ext_iff]
    let kept := es.filter fun e => decide (e ∈ S)
    have hkept : S.Subperm kept := hSw.1.subperm fun e he =>
      List.mem_filter.mpr ⟨hsub e he, decide_eq_true he⟩
    refine ⟨side, fun a ha => ?_, kept, List.filter_sublist, hl ▸ hkept.length_le, fun e he => ?_⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
      exact v.isLt
    · have heS : e ∈ S := of_decide_eq_true (List.mem_filter.mp he).2
      obtain ⟨h₁, h₂, hne, -⟩ := hSw.2 e heS
      have hcol : col ⟨e.1, h₁⟩ ≠ col ⟨e.2, h₂⟩ :=
        col.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl heS⟩
      have hs₁ := hside ⟨e.1, h₁⟩
      have hs₂ := hside ⟨e.2, h₂⟩
      simp only at hs₁ hs₂
      rw [hs₁, hs₂]
      omega

/-- **Completeness.** A well-formed feasible instance passes a certificate of at most
`3000 (|x| + 1)³` bits on an encoding `x`. -/
private theorem check_complete {x : List Bool} {n K : ℕ} {es : Edges}
    (hx : bitDecode x = some ((n, es, K) : MaxCutInstance))
    (hw : WellFormed (n, es, K)) (hf : MaxCutFeasible (n, es, K)) :
    ∃ c : Certificate, check (n, es, K) c = true ∧
      (bitEncode c).length ≤ 3000 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨hmc, hupg, hK⟩ := hw
  change 0 < K at hK
  -- The cut edges and the two coloring certificates.
  obtain ⟨side, -, L₀, hL₀, hKL, hcross⟩ := hf
  let S := L₀.take K
  have hs : S.Sublist es := (List.take_sublist _ _).trans hL₀
  have hl : S.length = K := by simp [S, Nat.min_eq_left hKL]
  have hSwf : GraphColoring.WellFormed (n, S, 2) := by
    refine ⟨hmc.1.sublist hs, fun e he => ?_⟩
    obtain ⟨h₁, h₂, hne, hrev⟩ := hmc.2 e (hs.subset he)
    exact ⟨h₁, h₂, hne, fun h => hrev (hs.subset h)⟩
  have hSbip : GraphColoring.GraphColoringFeasible (n, S, 2) := by
    let c : Fin n → Fin 2 := fun v => if v.val ∈ side then 0 else 1
    have hsep (u v : Fin n) (h : (u.val, v.val) ∈ S) : c u ≠ c v := by
      rcases hcross _ (List.mem_of_mem_take h) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [c, hu, hv]
    exact ⟨SimpleGraph.Coloring.mk c fun {u v} huv =>
      huv.2.elim (hsep u v) fun h => (hsep v u h).symm⟩
  obtain ⟨B, hB, hBl, hBb⟩ := complete hSwf hSbip
  have hall : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (edgeGraph n es).colorable_of_fintype
  obtain ⟨C, hC, hCl, hCb⟩ := complete (K := n) hmc hall
  -- The endpoints of edges, in increasing order.
  let endpts : List ℕ := es.flatMap fun e => [e.1, e.2]
  let W : List ℕ := (List.range n).filter fun v => decide (v ∈ endpts)
  have hWmem : ∀ v, v ∈ W ↔ v < n ∧ v ∈ endpts := fun v => by
    simp [W, List.mem_filter, List.mem_range]
  have hWp : W.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hWnd : W.Nodup := hWp.imp ne_of_lt
  have hWlen : W.length ≤ 2 * es.length := by
    have := (hWnd.subperm fun v hv => ((hWmem v).1 hv).2).length_le
    simpa [endpts, List.length_flatMap, Nat.mul_comm] using this
  have hfst : ∀ e ∈ es, e.1 ∈ W := fun e he =>
    (hWmem _).2 ⟨(hmc.2 e he).1, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  have hsnd : ∀ e ∈ es, e.2 ∈ W := fun e he =>
    (hWmem _).2 ⟨(hmc.2 e he).2.1, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  obtain ⟨e₀, he₀⟩ : ∃ e, e ∈ es := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil S (List.ne_nil_of_length_pos (hl ▸ hK))
    exact ⟨e, hs.subset he⟩
  let k := W.length
  have hk : 0 < k := List.length_pos_of_mem (hfst e₀ he₀)
  have hWlt : ∀ j : Fin k, W[j.val] < n := fun j => ((hWmem _).1 (List.getElem_mem _)).1
  let emb : Fin k → Fin n := fun j => ⟨W[j.val], hWlt j⟩
  have hemb : Function.Injective emb := fun i j h =>
    Fin.ext ((hWnd.getElem_inj_iff).1 (congrArg Fin.val h))
  -- The subgraph induced on the endpoints is an undirected path graph with a small host.
  have hG' : DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph
      ((edgeGraph n es).comap emb) := by
    obtain ⟨m₀, T, hT, P, hp, hG⟩ := hupg
    exact ⟨m₀, T, hT, fun j => P (emb j), fun j => hp (emb j),
      fun i j hij => hG _ _ (hemb.ne hij)⟩
  obtain ⟨m, hm4, T₀, hT₀, P, hp, hG⟩ := exists_small_host hk hG'
  choose a b p hpath hsupp using hp
  have : Nonempty (Fin m) := hT₀.connected.nonempty
  have hm : 0 < m := Fin.pos_iff_nonempty.2 this
  let r : Fin m := ⟨0, hm⟩
  have hex : ∀ w : Fin m, w ≠ r → ∃ q, T₀.Adj w q ∧ T₀.dist r q + 1 = T₀.dist r w :=
    fun w hw => SimpleGraph.exists_parent hT₀.connected hw
  let par : Fin m → Fin m := fun w => if hw : w = r then r else Classical.choose (hex w hw)
  have hpar : ∀ w, w ≠ r → T₀.Adj w (par w) ∧ T₀.dist r (par w) + 1 = T₀.dist r w := by
    intro w hw
    simp only [par, hw, ↓reduceDIte]
    exact Classical.choose_spec (hex w hw)
  let dep : Fin m → ℕ := fun w => T₀.dist r w
  have hdep : ∀ w, w ≠ r → dep (par w) < dep w := fun w hw => by
    have := (hpar w hw).2
    simp only [dep]
    omega
  let Trec := SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b
  have hTrec : Trec.IsTree := isTree_of_parent r par dep hdep
  have hle : Trec ≤ T₀ := by
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hpar u hu).1
    · exact (hpar v hv).1.symm
  have hge : T₀ ≤ Trec := (SimpleGraph.isTree_iff_minimal_connected.1 hT₀).2 hTrec.connected hle
  -- The certificate.
  let R : List NRec := (List.finRange m).map fun w : Fin m => (w.val, dep w, (par w).val)
  let Lp : Fin k → List ℕ := fun j => (p j).support.map Fin.val
  let Ps : List PRec := (List.finRange k).map fun j : Fin k => ((emb j).val, Lp j)
  have hPkeys : Ps.map (·.1) = W := by
    simp only [Ps, List.map_map, Function.comp_def, emb]
    exact List.ext_getElem (by simp [k]) fun i h₁ h₂ => by simp
  have hPmem : ∀ v ∈ W, ∃ P ∈ Ps, P.1 = v := fun v hv => by
    rw [← hPkeys] at hv
    obtain ⟨P, hP, hPv⟩ := List.mem_map.1 hv
    exact ⟨P, hP, hPv⟩
  refine ⟨(C, S, B, m, R, Ps), ?_, ?_⟩
  · have hRkeys : R.map (·.1) = List.range m := by
      simp only [R, List.map_map, Function.comp_def]
      exact List.map_coe_finRange_eq_range
    have hmemR : ∀ w : Fin m, (w.val, dep w, (par w).val) ∈ R := fun w =>
      List.mem_map.2 ⟨w, List.mem_finRange w, rfl⟩
    have htree : ∀ u v : Fin m, T₀.Adj u v → treeAdj R u v = true := by
      intro u v huv
      have h := hge huv
      rw [SimpleGraph.fromRel_adj] at h
      simp only [treeAdj, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      rcases h.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨_, hmemR u, fun h => hu (Fin.ext h), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, hmemR v, fun h => hv (Fin.ext h), Or.inr ⟨rfl, rfl⟩⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC, hB⟩, hK⟩, hl⟩, fun e he => hs.subset he⟩, by simp [R]⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine ascending_iff.2 ⟨by simp [R, hm.ne'], ?_, ?_⟩
      · rw [hRkeys]
        exact List.pairwise_lt_range
      · intro ρ hρ
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
        exact w.2
    · intro ρ hρ
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      simp only [recOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
      by_cases hw : w = r
      · exact Or.inl (by rw [hw])
      · exact Or.inr ⟨_, hmemR (par w), rfl, hdep w hw⟩
    · refine ascending_iff.2 ⟨by simp [Ps]; omega, ?_, ?_⟩
      · rw [hPkeys]
        exact hWp
      · intro P hP
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP
        exact (emb j).2
    · intro P hP
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP
      have hLne : Lp j ≠ [] := by simp [Lp]
      simp only [pathOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact (hpath j).support_nodup.map Fin.val_injective
      · intro a ha
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
        exact w.2
      · have := List.length_pos_of_ne_nil hLne
        simp only [List.length_append, List.length_tail, List.length_singleton]
        omega
      · refine zip_of_isChain (R := fun a b => b = m ∨ treeAdj R a b = true) hLne ?_
        refine List.isChain_append.2 ⟨?_, .singleton _, fun _ _ _ hy => Or.inl ?_⟩
        · rw [List.isChain_map]
          exact (p j).isChain_adj_support.imp fun u w huw => Or.inr (htree u w huw)
        · simpa using hy.symm
    · intro P hP Q hQ
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hP
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hQ
      simp only [cellOk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      by_cases hij : (emb i).val = (emb j).val
      · exact Or.inl hij
      refine Or.inr (Bool.eq_iff_iff.2 ?_)
      have hne : i ≠ j := fun h => hij (by rw [h])
      rw [linked_iff (a := emb i) (b := emb j)]
      change ((edgeGraph n es).comap emb).Adj i j ↔ _
      rw [hG i j hne]
      simp only [meets, List.any_eq_true, List.contains_iff_mem, Lp, List.mem_map,
        Finset.Nonempty, Finset.mem_inter, ← hsupp, List.mem_toFinset]
      constructor
      · rintro ⟨w, hwi, hwj⟩
        exact ⟨_, ⟨w, hwi, rfl⟩, ⟨w, hwj, rfl⟩⟩
      · rintro ⟨_, ⟨w, hwi, rfl⟩, ⟨w', hwj, he⟩⟩
        exact ⟨w, hwi, Fin.ext he ▸ hwj⟩
    · intro e he
      obtain ⟨P, hP, hP₁⟩ := hPmem _ (hfst e he)
      obtain ⟨Q, hQ, hQ₂⟩ := hPmem _ (hsnd e he)
      rw [ends, Bool.and_eq_true]
      exact ⟨List.any_eq_true.2 ⟨P, hP, decide_eq_true hP₁⟩,
        List.any_eq_true.2 ⟨Q, hQ, decide_eq_true hQ₂⟩⟩
  · -- The size of the certificate.
    have hes : es.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hSl : S.length ≤ x.length := hs.length_le.trans hes
    have hns : n.size ≤ x.length + 1 := by
      have h : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
      rw [← h]
      have := length_frames x
      exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans (by omega)
    have hkN : k ≤ 2 * x.length := hWlen.trans (by omega)
    have hm8 : m ≤ 8 * x.length := by
      have : m ≤ 4 * k := hm4
      omega
    have hsz : ∀ a K : ℕ, a < K → a.size ≤ K := fun a K ha =>
      Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
    have hdist : ∀ w : Fin m, dep w < m := fun w => by
      obtain ⟨q', hq', hlen⟩ := hT₀.connected.exists_path_of_dist r w
      have := hq'.length_lt
      simp only [dep]
      rw [← hlen]
      simpa using this
    have h₁ := witness_length_le C (2 * es.length) hCb
    have h₂ := MinimumEquivalentDigraph.length_encode_list_le S (3 * n.size + 1) fun e he => by
      have g₁ := Nat.size_le_size (hmc.2 e (hs.subset he)).1.le
      have g₂ := Nat.size_le_size (hmc.2 e (hs.subset he)).2.1.le
      dsimp only at g₁ g₂
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have h₃ := witness_length_le B (2 * S.length) hBb
    have h₄ : (bitEncode m).length ≤ m := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    have h₅ : (bitEncode R).length ≤ R.length * (2 * (5 * m + 2) + 1) := by
      refine MaximumLeafSpanningTree.length_encode_list_le R fun ρ hρ => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hρ
      exact length_encode_nrec_le _ w.2 (hdist w) (par w).2
    have h₆ : (bitEncode Ps).length ≤
        Ps.length * (2 * (2 * (x.length + 1) + 1 + m * (2 * m + 1)) + 1) := by
      refine MaximumLeafSpanningTree.length_encode_list_le Ps fun P hP => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP
      have hL := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le (Lp j) m
        (by
          have := ((hpath j).support_nodup).length_le_card
          simpa [Lp] using this)
        (fun a ha => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
          exact w.2)
      change (delimit (bitEncode (emb j).val) ++ bitEncode (Lp j)).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have := Nat.size_le_size (emb j).2.le
      omega
    have hRl : R.length = m := by simp [R]
    have hPl : Ps.length = k := by simp [Ps]
    rw [hRl] at h₅
    rw [hPl] at h₆
    rw [hCl] at h₁
    rw [hBl] at h₃
    change (delimit (bitEncode C) ++ (delimit (bitEncode S) ++ (delimit (bitEncode B) ++
      (delimit (bitEncode m) ++ (delimit (bitEncode R) ++ bitEncode Ps))))).length ≤ _
    simp only [List.length_append, length_delimit]
    set N := x.length
    have e₁ : (bitEncode C).length ≤ 12 * (N * N) + 3 * N :=
      calc (bitEncode C).length ≤ es.length * (6 * (2 * es.length) + 3) := h₁
        _ ≤ N * (6 * (2 * N) + 3) := Nat.mul_le_mul hes (by omega)
        _ = 12 * (N * N) + 3 * N := by ring
    have e₂ : (bitEncode S).length ≤ 6 * (N * N) + 9 * N :=
      calc (bitEncode S).length ≤ S.length * (2 * (3 * n.size + 1) + 1) := h₂
        _ ≤ N * (6 * N + 9) := Nat.mul_le_mul hSl (by omega)
        _ = 6 * (N * N) + 9 * N := by ring
    have e₃ : (bitEncode B).length ≤ 12 * (N * N) + 3 * N :=
      calc (bitEncode B).length ≤ S.length * (6 * (2 * S.length) + 3) := h₃
        _ ≤ N * (6 * (2 * N) + 3) := Nat.mul_le_mul hSl (by omega)
        _ = 12 * (N * N) + 3 * N := by ring
    have e₅ : (bitEncode R).length ≤ 640 * (N * N) + 40 * N :=
      calc (bitEncode R).length ≤ m * (2 * (5 * m + 2) + 1) := h₅
        _ ≤ (8 * N) * (2 * (5 * (8 * N) + 2) + 1) := Nat.mul_le_mul hm8 (by omega)
        _ = 640 * (N * N) + 40 * N := by ring
    have e₆' : m * (2 * m + 1) ≤ (8 * N) * (2 * (8 * N) + 1) := Nat.mul_le_mul hm8 (by omega)
    have e₆ : (bitEncode Ps).length ≤ 512 * (N * N * N) + 40 * (N * N) + 14 * N :=
      calc (bitEncode Ps).length ≤ k * (2 * (2 * (N + 1) + 1 + m * (2 * m + 1)) + 1) := h₆
        _ ≤ (2 * N) * (2 * (2 * (N + 1) + 1 + (8 * N) * (2 * (8 * N) + 1)) + 1) :=
          Nat.mul_le_mul hkN (by omega)
        _ = 512 * (N * N * N) + 40 * (N * N) + 14 * N := by ring
    have hcube : 3000 * (N + 1) ^ 3 = 3000 * (N * N * N) + 9000 * (N * N) + 9000 * N + 3000 := by
      ring
    rw [hcube]
    have := h₄.trans hm8
    linarith

/-! ### The check on raw bit strings -/

open MaximumLeafSpanningTree (gcInst gcCheck_eq keyLtRaw inListRaw pairEqRaw_eq)

/-- The raw path record `P` belongs to the raw vertex `a`, read on `delimit a ++ P`. -/
private def keyRaw (a P : Bits) : Bool := decide (decodeNat (firstFrame P) = decodeNat a)

/-- `ends` on raw records and a raw edge, read on `delimit Ps ++ e`. -/
private def endsRaw (Ps e : Bits) : Bool :=
  anyF keyRaw (firstFrame e) Ps && anyF keyRaw (afterFrame e) Ps

/-- The check on the raw fields `N`, `E`, `K` of an instance and `C`, `S`, `B`, `M`, `R`, `P` of a
certificate. -/
private def fields (N E K C S B M R P : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit S ++ bitEncode (2 : ℕ))) B &&
    decide (0 < decodeNat K) && frameCountEq K S && allF inListRaw E S &&
    frameCountEq M R && all2 keyLtRaw [] R (afterFrame R ++ delimit (delimit M ++ [false])) &&
    allF recOkRaw R R &&
    all2 keyLtRaw [] P (afterFrame P ++ delimit (delimit N)) &&
    allF pathOkRaw (delimit M ++ R) P &&
    allF rowRaw (delimit E ++ P) P &&
    allF endsRaw P E

/-- **The verifier.** The instance and the certificate decode, and the check passes on the raw
fields `N`, `E`, `K` of the instance and `C`, `S`, `B`, `M`, `R`, `P` of the certificate. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (firstFrame (afterFrame (afterFrame q.2)))
      (firstFrame (afterFrame (afterFrame (afterFrame q.2))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame q.2)))))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame q.2)))))

/-! ### The raw check reads the decoded instance -/

private theorem endsRaw_eq {Pw ew : Bits} {Ps : List PRec} {e : ℕ × ℕ}
    (hP : bitDecode Pw = some Ps) (he : bitDecode ew = some e) : endsRaw Pw ew = ends Ps e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  have hkey (a : Bits) (v : ℕ) (ha : decodeNat a = v) :
      anyF keyRaw a Pw = Ps.any fun P => decide (P.1 = v) :=
    anyF_decode hP fun Qw Q hQ => by
      simp only [keyRaw, Option.some.inj (decode_pair_fields hQ).1, ha]
  rw [endsRaw, ends, hkey _ _ (Option.some.inj h₁), hkey _ _ (Option.some.inj h₂)]

/-- On a decoded instance and certificate the verifier computes `check`. -/
private theorem verify_of_decode {x w : Bits} {i : MaxCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify (x, w) = check i c := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨C, S, B, m, R, Ps⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hB, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hM, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hR, hP⟩ := decode_pair_fields hw₄
  have hcol : GraphColoring.Verification.gcCheck
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame w)) ++ bitEncode (2 : ℕ)))
      (firstFrame (afterFrame (afterFrame w))) = ok n 2 S B := by
    simp only [GraphColoring.Verification.gcCheck,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hS, hB, bitDecode_bitEncode, Option.map_some]
  have hin : ∀ t (e : ℕ × ℕ), bitDecode t = some e →
      inListRaw (firstFrame (afterFrame x)) t = decide (e ∈ es) := fun t e ht => by
    rw [inListRaw, anyF_decode hE (Q := fun q => decide (e = q)) fun _ _ h => pairEqRaw_eq ht h]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, heq⟩
      rwa [of_decide_eq_true heq]
    · exact fun he => ⟨e, he, decide_eq_true rfl⟩
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [fields, gcCheck_eq hN hE hC, hcol, frameCountEq_decode hS,
    allF_decode hS (Q := fun e => decide (e ∈ es)) hin,
    frameCountEq_decode hR, ascRaw_eq hR (decode_nrecSentinel _),
    allF_decode hR (Q := recOk R) (fun ρw ρ hρ => recOkRaw_eq hR hρ),
    ascRaw_eq hP (decode_precSentinel _),
    allF_decode hP (Q := pathOk m R) (fun Pw P hPw => pathOkRaw_eq hM hR hPw),
    allF_decode hP (Q := fun P => Ps.all (cellOk es P)) (fun Pw P hPw => rowRaw_eq hE hP hPw),
    allF_decode hE (Q := ends Ps) (fun ew e he => endsRaw_eq hP he),
    Option.some.inj hN, Option.some.inj hM, Option.some.inj hK]
  rfl

/-! ### The verifier is polynomial-time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyEnds : IsPolyTime fun s => endsRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hKey : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  exact combine Bool.and (polyAnyF hKey (hA.comp hF) hF) (polyAnyF hKey (hA.comp hA) hF)

/-- The check on raw fields is polynomial-time. -/
private theorem polyFields {N E K C S B M R P : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hS : IsPolyTime S)
    (hB : IsPolyTime B) (hM : IsPolyTime M) (hR : IsPolyTime R) (hP : IsPolyTime P) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (S s) (B s) (M s) (R s) (P s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hKey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hIn : IsPolyTime fun s => inListRaw (firstFrame s) (afterFrame s) :=
    polyAnyF (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA))) hA hF
  have g₁ := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have g₂ := (polyPair (polyPack hN (polyPack hS (polyConst (bitEncode (2 : ℕ))))) hB).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have g₃ := polyNatLt (polyConst []) hK
  have g₄ := polyFrameCountEq hK hS
  have g₅ := polyAllF hIn hE hS
  have g₆ := polyFrameCountEq hM hR
  have g₇ := polyAll2 hKey (polyConst []) hR
    (polyAppend (hR.comp hA) ((polyPack hM (polyConst [false])).comp polyDelimit))
  have g₈ := polyAllF polyRecOk hR hR
  have g₉ := polyAll2 hKey (polyConst []) hP
    (polyAppend (hP.comp hA) ((hN.comp polyDelimit).comp polyDelimit))
  have g₁₀ := polyAllF polyPathOk (polyPack hM hR) hP
  have g₁₁ := polyAllF polyRow (polyPack hE hP) hP
  have g₁₂ := polyAllF polyEnds hP hE
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and g₁ g₂) g₃) g₄) g₅) g₆) g₇) g₈) g₉)
        g₁₀) g₁₁) g₁₂

/-- The verifier is polynomial-time. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hedges := polyDecodable_list hpair
  have hinst : PolyDecodable MaxCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hedges polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hedges (polyDecodable_prod hedges (polyDecodable_prod hedges
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpair))
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_list polyDecodable_nat)))))))
  have hW₁ := hW.comp hA
  have hW₂ := hW₁.comp hA
  have hW₃ := hW₂.comp hA
  have hW₄ := hW₃.comp hA
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyFields (hX.comp hF) ((hX.comp hA).comp hF) ((hX.comp hA).comp hA) (hW.comp hF)
      (hW₁.comp hF) (hW₂.comp hF) (hW₃.comp hF) (hW₄.comp hF) (hW₄.comp hA))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **SIMPLE MAX CUT for undirected path graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutUndirectedPathGraphs_mem_NP :
    simpleMaxCutUndirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3000 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutUndirectedPathGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [simpleMaxCutUndirectedPathGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using hlen
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutUndirectedPathGraphs
