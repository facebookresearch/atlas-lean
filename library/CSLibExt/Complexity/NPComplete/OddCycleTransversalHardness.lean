/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OddCycleTransversalDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# SAT reduces to ODD CYCLE TRANSVERSAL

This module proves `satDec_polyManyOneRed_oddCycleTransversal`: SAT reduces to ODD CYCLE
TRANSVERSAL.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing edges_sublist mem_edges)

/-! ### The triangle gadget -/

-- SAT reduces to VERTEX COVER, so it suffices to reduce VERTEX COVER to ODD CYCLE TRANSVERSAL.
-- The edge at position `j` of the edge list gets a new vertex `n + j`, its apex, joined to both
-- ends of the edge, so that every edge lies on a triangle.
private def apexEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun p => [(p.1.1, n + p.2), (p.1.2, n + p.2)]

-- The graph with the apexes, and the same bound `k`. Removing a vertex cover leaves the original
-- vertices pairwise nonadjacent, so coloring them `0` and the apexes `1` is proper. Conversely,
-- a removed set meets every triangle, and moving each removed apex to an end of its edge gives a
-- vertex cover that is no larger.
private def gadget (n k : ℕ) (es : List (ℕ × ℕ)) : OddCycleTransversalInstance :=
  (n + es.length, es ++ apexEdges n es, k)

private theorem mem_apexEdges {n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ apexEdges n es ↔
      ∃ j, ∃ hj : j < es.length, e = (es[j].1, n + j) ∨ e = (es[j].2, n + j) := by
  constructor
  · intro he
    obtain ⟨⟨d, j⟩, hd, he⟩ := List.mem_flatMap.mp he
    rw [List.mem_zipIdx_iff_getElem?] at hd
    obtain ⟨hj, hjd⟩ := List.getElem?_eq_some_iff.mp hd
    simp only at hj hjd he
    refine ⟨j, hj, ?_⟩
    rw [hjd]
    simpa using he
  · rintro ⟨j, hj, he⟩
    refine List.mem_flatMap.mpr ⟨(es[j], j), ?_, by simpa using he⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hj]

-- Every apex edge from position `j` on ends at an apex numbered at least `n + j`.
private theorem le_snd_of_mem {n : ℕ} :
    ∀ (es : List (ℕ × ℕ)) (j : ℕ) (e : ℕ × ℕ),
      e ∈ (es.zipIdx j).flatMap (fun p => [(p.1.1, n + p.2), (p.1.2, n + p.2)]) → n + j ≤ e.2
  | [], _, _, he => by simp at he
  | d :: es, j, e, he => by
    rw [List.zipIdx_cons, List.flatMap_cons] at he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    · have := le_snd_of_mem es (j + 1) e he
      omega

private theorem nodup_apex {n : ℕ} :
    ∀ (es : List (ℕ × ℕ)) (j : ℕ), (∀ d ∈ es, d.1 ≠ d.2) →
      ((es.zipIdx j).flatMap (fun p => [(p.1.1, n + p.2), (p.1.2, n + p.2)])).Nodup
  | [], _, _ => by simp
  | d :: es, j, hne => by
    rw [List.zipIdx_cons, List.flatMap_cons]
    have hd := hne d (by simp)
    refine List.nodup_append.mpr ⟨?_, nodup_apex es (j + 1) fun d' h => hne d' (by simp [h]),
      ?_⟩
    · simp [hd]
    · intro a ha b hb hab
      subst hab
      have := le_snd_of_mem es (j + 1) a hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp at this

private theorem wellFormed_gadget {n k : ℕ} {es : List (ℕ × ℕ)} (hnd : es.Nodup)
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (gadget n k es) := by
  have hap (e : ℕ × ℕ) (he : e ∈ apexEdges n es) :
      e.1 < n ∧ n ≤ e.2 ∧ e.2 < n + es.length := by
    obtain ⟨j, hj, h | h⟩ := mem_apexEdges.mp he <;> subst h <;>
      have := hinc _ (List.getElem_mem hj) <;> simp <;> omega
  refine ⟨List.nodup_append.mpr ⟨hnd, nodup_apex es 0 fun d hd => (hinc d hd).1.ne, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    have h₁ := hinc a ha
    have h₂ := hap a hb
    omega
  · intro e he
    simp only [gadget] at he ⊢
    rcases List.mem_append.mp he with he | he
    · have h₁ := hinc e he
      refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · have := hinc _ hr
        omega
      · have := hap _ hr
        omega
    · have h₁ := hap e he
      refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · have := hinc _ hr
        omega
      · have := hap _ hr
        omega

/-! ### Covers and transversals -/

-- For `k` at most the number `n` of vertices, a transversal of at most `k` vertices of the
-- gadget exists exactly when the graph has a vertex cover of exactly `k` vertices. The edge
-- list `es` lists the edges of the graph, each once, as increasing pairs.
private theorem feasible_iff {n k : ℕ} {bits : List Bool} {es : List (ℕ × ℕ)}
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hmem : ∀ u v, u < v → v < n → ((u, v) ∈ es ↔ adjBits n bits u v = true)) (hk : k ≤ n) :
    OddCycleTransversalFeasible (gadget n k es) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  set G := edgeGraph (n + es.length) (es ++ apexEdges n es) with hG
  change (∃ S : Finset (Fin (n + es.length)), S.card ≤ k ∧
    (G.induce (↑Sᶜ : Set (Fin (n + es.length)))).IsBipartite) ↔ _
  -- Adjacency in the gadget.
  have hadj (a b : Fin (n + es.length)) :
      G.Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ++ apexEdges n es ∨
        ((b : ℕ), (a : ℕ)) ∈ es ++ apexEdges n es) := by
    simp [hG, edgeGraph, SimpleGraph.fromRel_adj]
  have hap (e : ℕ × ℕ) (he : e ∈ apexEdges n es) : e.1 < n ∧ n ≤ e.2 := by
    obtain ⟨j, hj, h | h⟩ := mem_apexEdges.mp he <;> subst h <;>
      have := hinc _ (List.getElem_mem hj) <;> simp <;> omega
  constructor
  · rintro ⟨S, hS, ⟨C⟩⟩
    -- Every triangle meets `S`: a proper coloring with two colors has no triangle.
    have htri (j : ℕ) (hj : j < es.length) :
        (⟨es[j].1, by have := hinc _ (List.getElem_mem hj); omega⟩ : Fin (n + es.length)) ∈ S ∨
          (⟨es[j].2, by have := hinc _ (List.getElem_mem hj); omega⟩ : Fin (n + es.length)) ∈ S ∨
          (⟨n + j, by omega⟩ : Fin (n + es.length)) ∈ S := by
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨h₁, h₂, h₃⟩ := hcon
      have he := List.getElem_mem hj
      have hlt := hinc _ he
      have hm₁ : (es[j].1, n + j) ∈ apexEdges n es := mem_apexEdges.mpr ⟨j, hj, Or.inl rfl⟩
      have hm₂ : (es[j].2, n + j) ∈ apexEdges n es := mem_apexEdges.mpr ⟨j, hj, Or.inr rfl⟩
      let x : ↥(↑Sᶜ : Set (Fin (n + es.length))) := ⟨_, by simpa using h₁⟩
      let y : ↥(↑Sᶜ : Set (Fin (n + es.length))) := ⟨_, by simpa using h₂⟩
      let z : ↥(↑Sᶜ : Set (Fin (n + es.length))) := ⟨_, by simpa using h₃⟩
      have c₁ : C x ≠ C y := C.valid (show G.Adj x.1 y.1 from (hadj _ _).mpr
        ⟨fun h => by simp [x, y, Fin.ext_iff] at h; omega,
          Or.inl (List.mem_append_left _ he)⟩)
      have c₂ : C x ≠ C z := C.valid (show G.Adj x.1 z.1 from (hadj _ _).mpr
        ⟨fun h => by simp [x, z, Fin.ext_iff] at h; omega,
          Or.inl (List.mem_append_right _ hm₁)⟩)
      have c₃ : C y ≠ C z := C.valid (show G.Adj y.1 z.1 from (hadj _ _).mpr
        ⟨fun h => by simp [y, z, Fin.ext_iff] at h; omega,
          Or.inl (List.mem_append_right _ hm₂)⟩)
      have key : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y ≠ z → False := by decide
      exact key _ _ _ c₁ c₂ c₃
    -- Move each apex of `S` to the first end of its edge.
    let φ : Fin (n + es.length) → Fin n := fun a =>
      if h : (a : ℕ) < n then ⟨a, h⟩ else
        ⟨(es[(a : ℕ) - n]'(by omega)).1, (hinc _ (List.getElem_mem (by omega))).1.trans
          (hinc _ (List.getElem_mem (by omega))).2⟩
    have hcard : (S.image φ).card ≤ k := (Finset.card_image_le).trans hS
    obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq hcard (by simpa using hk)
    -- The image of `S` covers every edge.
    have cover (a b : Fin n) (hab : a < b) (hbit : adjBits n bits a b = true) :
        a ∈ S.image φ ∨ b ∈ S.image φ := by
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((hmem _ _ hab b.isLt).mpr hbit)
      rcases htri j hj with h | h | h
      · refine Or.inl (Finset.mem_image.mpr ⟨_, h, ?_⟩)
        simp only [φ, he, a.isLt, ↓reduceDIte]
      · refine Or.inr (Finset.mem_image.mpr ⟨_, h, ?_⟩)
        simp only [φ, he, b.isLt, ↓reduceDIte]
      · refine Or.inl (Finset.mem_image.mpr ⟨_, h, ?_⟩)
        simp only [φ, show ¬ n + j < n by omega, ↓reduceDIte, Nat.add_sub_cancel_left, he]
    refine ⟨s, hs, SimpleGraph.IsVertexCover.subset (Finset.coe_subset.mpr hsub) ?_⟩
    intro a b hab
    obtain ⟨hne, hbit⟩ := hab
    rcases lt_or_gt_of_ne hne with h | h
    · exact cover a b h hbit
    · exact (cover b a h (by rwa [adjBits, min_comm, max_comm])).symm
  · rintro ⟨s, hs, hcov⟩
    let S : Finset (Fin (n + es.length)) := s.map (Fin.castLEEmb (Nat.le_add_right n _))
    have hS (a : Fin (n + es.length)) (ha : (a : ℕ) < n) : a ∈ S ↔ (⟨a, ha⟩ : Fin n) ∈ s := by
      simp only [S, Finset.mem_map, Fin.castLEEmb_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro h
        exact ⟨_, h, rfl⟩
    -- An edge of the graph between two kept vertices would be uncovered.
    have hkeep (u v : Fin (n + es.length)) (hu : u ∉ S) (hv : v ∉ S)
        (he : ((u : ℕ), (v : ℕ)) ∈ es) : False := by
      obtain ⟨huv, hvn⟩ := hinc _ he
      have hc := hcov (v := ⟨u, by omega⟩) (w := ⟨v, hvn⟩)
        ⟨fun h => by simp [Fin.ext_iff] at h; omega, (hmem _ _ huv hvn).mp he⟩
      rcases hc with hc | hc
      · exact hu ((hS u (by omega)).mpr hc)
      · exact hv ((hS v hvn).mpr hc)
    refine ⟨S, by simp [S, hs], ⟨SimpleGraph.Coloring.mk
      (fun v => if ((v : Fin (n + es.length)) : ℕ) < n then 0 else 1) ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [SimpleGraph.induce_adj, hadj] at hab
    obtain ⟨hne, hab⟩ := hab
    replace ha : a ∉ S := by simpa using ha
    replace hb : b ∉ S := by simpa using hb
    rcases hab with he | he <;> rcases List.mem_append.mp he with he | he
    · exact (hkeep _ _ ha hb he).elim
    · have := hap _ he
      simp only at this
      simp [this.1, show ¬ (b : ℕ) < n by omega]
    · exact (hkeep _ _ hb ha he).elim
    · have := hap _ he
      simp only at this
      simp [this.1, show ¬ (a : ℕ) < n by omega]

/-! ### Polynomial time -/

-- A parsed VERTEX COVER instance `(n, E, k, _)` with `k ≤ n` goes to the gadget. For larger `k`
-- there is no vertex cover of exactly `k` vertices, and the output is the instance `bad`, which
-- is not well formed.
private def bad : OddCycleTransversalInstance := (0, [(0, 0)], 0)

private def octOf (p : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : OddCycleTransversalInstance :=
  if p.2.2.1 ≤ p.1 then gadget p.1 p.2.2.1 p.2.1 else bad

private theorem polyAdd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) :=
  ⟨fun x => encodeNat (decodeNat (FrameLoop.firstFrame x) + decodeNat (FrameLoop.afterFrame x)),
    FrameLoop.polyEncodeAdd FrameLoop.polyFirstFrame FrameLoop.polyAfterFrame, fun p => by
      obtain ⟨a, b⟩ := p
      simp [PolyRaw.encode_pair, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit]⟩

private theorem polyOctOf : PolyRaw octOf := by
  have hn : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.1) := PolyRaw.fst
  have hes : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hk : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  have hlt : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => decide (p.1 < p.2.2.1)) :=
    PolyRaw.comp (PolyRaw.pair hn hk) PolyRaw.natLt
  have htest : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => !decide (p.1 < p.2.2.1)) :=
    PolyRaw.boolOp (fun u _ => !u) hlt hlt
  have hcount : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.1 + p.2.1.length) :=
    PolyRaw.comp (PolyRaw.pair hn (PolyRaw.comp hes PolyRaw.length)) polyAdd
  have hpiece : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
      [(q.2.1.1, q.1.1 + q.2.2), (q.2.1.2, q.1.1 + q.2.2)]) := by
    have hapex : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) =>
        q.1.1 + q.2.2) :=
      PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
        (PolyRaw.comp PolyRaw.snd PolyRaw.snd)) polyAdd
    have hu : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.1) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.fst
    have hv : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.2) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.fst) PolyRaw.snd
    exact PolyRaw.cons (PolyRaw.pair hu hapex) (PolyRaw.singleton (PolyRaw.pair hv hapex))
  have hedges : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => apexEdges p.1 p.2.1) :=
    PolyRaw.listFlatMapIdx (h := fun p => p.2.1)
      (f := fun (p : ℕ × List (ℕ × ℕ) × ℕ × ℕ) (d : (ℕ × ℕ) × ℕ) =>
        [(d.1.1, p.1 + d.2), (d.1.2, p.1 + d.2)]) hes hpiece
  have hgadget : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => gadget p.1 p.2.2.1 p.2.1) :=
    PolyRaw.pair hcount (PolyRaw.pair (PolyRaw.append hes hedges) hk)
  refine (PolyRaw.ite htest hgadget (PolyRaw.const bad)).congr fun p => ?_
  simp only [octOf, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]

/-! ### The reduction -/

-- The map on bit strings: the CLIQUE-to-DENSEST-k-SUBGRAPH conversion parses the input, and
-- the parsed instance goes through `octOf`; input that does not parse goes to `bad`.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim bad octOf)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical (ℕ × List (ℕ × ℕ) × ℕ × ℕ) :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable (ℕ × List (ℕ × ℕ) × ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
    (PolyRaw.decodeElim hc hd polyOctOf bad)).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem bad_rejected : oddCycleTransversalDec (bitEncode bad) = false := by
  simp [oddCycleTransversalDec, bitDecode_bitEncode, bad, WellFormed]

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = oddCycleTransversalDec (reduce x) := by
  have hnone : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) [] = none := rfl
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [reduce, show cliqueToDensest x = [] by simp [cliqueToDensest, hx], hnone,
      Option.elim_none, bad_rejected]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hy : cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
      simp [cliqueToDensest, hb]
    rw [reduce, hy, bitDecode_bitEncode, Option.elim_some]
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    unfold octOf
    split_ifs with hk
    · simp only [oddCycleTransversalDec, bitDecode_bitEncode, decide_eq_true_eq]
      rw [and_iff_right (wellFormed_gadget
        ((pairs_nodup n).sublist (edges_sublist n bits)) fun e he => edge_increasing he)]
      exact (feasible_iff (fun e he => edge_increasing he)
        (fun u v huv hv => mem_edges hb huv hv) hk).symm
    · rw [bad_rejected]
      refine iff_of_false ?_ (by simp)
      rintro ⟨s, hs, -⟩
      have := s.card_le_univ
      simp only [Fintype.card_fin] at this
      simp only [not_le] at hk
      omega
  · rw [reduce, show cliqueToDensest (encodeKG k n bits) = [] by simp [cliqueToDensest, hb],
      hnone, Option.elim_none, bad_rejected]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to ODD CYCLE TRANSVERSAL.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), ODD CYCLE TRANSVERSAL (vertex deletion to a bipartite graph). -/
public theorem satDec_polyManyOneRed_oddCycleTransversal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec oddCycleTransversalDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
