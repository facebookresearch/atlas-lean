/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KMedianDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# SAT reduces to k-MEDIAN

This module proves `satDec_polyManyOneRed_kMedian`: SAT reduces to k-MEDIAN (GENERALIZED,
NONMETRIC).
-/

namespace MetaMathlibExt.Complexity.NPComplete.KMedian

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)

/-! ### Clients and locations -/

-- SAT reduces to VERTEX COVER, so it suffices to reduce VERTEX COVER to k-MEDIAN. The clients
-- are the edges, and the locations are the ends of the edges, listed edge by edge; a vertex on
-- several edges gives several locations with the same label.
private def labels (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

-- The cost of serving the edge `e` from a location is `0` when the label of the location is an
-- end of `e`, and `1` otherwise. With budget `0`, the labels of at most `k` open locations then
-- form a vertex cover of at most `k` vertices, and conversely.
private def costRow (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : List ℕ :=
  (labels es).map fun v => if v = e.1 ∨ v = e.2 then 0 else 1

private def medianOf (k : ℕ) (es : List (ℕ × ℕ)) : KMedianInstance :=
  (es.map (costRow es), k, 0)

private theorem mem_labels {es : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ labels es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 :=
  List.mem_flatMap.trans <| exists_congr fun e => and_congr_right fun _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]

private theorem length_costRow (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (costRow es e).length = (labels es).length :=
  List.length_map ..

-- An entry of a cost row inside the row is `0` exactly when its label is an end of the edge.
private theorem costRow_getD_eq_zero {es : List (ℕ × ℕ)} {e : ℕ × ℕ} {l : ℕ}
    (hl : l < (labels es).length) :
    (costRow es e).getD l 0 = 0 ↔ (labels es)[l] = e.1 ∨ (labels es)[l] = e.2 := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_costRow])]
  simp only [costRow, List.getElem_map]
  split <;> simp_all

/-! ### Covers and medians -/

-- For `k` at most the number `n` of vertices, at most `k` locations of total cost `0` exist
-- exactly when the graph has a vertex cover of exactly `k` vertices. The edge list `es` lists
-- the edges of the graph, each once, as increasing pairs.
private theorem feasible_iff {n k : ℕ} {bits : List Bool} {es : List (ℕ × ℕ)}
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hmem : ∀ u v, u < v → v < n → ((u, v) ∈ es ↔ adjBits n bits u v = true)) (hk : k ≤ n) :
    KMedianFeasible (medianOf k es) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  set L := labels es with hL
  have hrow (c : ℕ) (hc : c < es.length) :
      (es.map (costRow es)).getD c [] = costRow es es[c] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
  -- The locations of the instance: those of the first row, which are all of them.
  have hloc : ((es.map (costRow es)).getD 0 []).length = L.length ∨ es = [] := by
    rcases es with _ | ⟨e, es'⟩
    · exact Or.inr rfl
    · exact Or.inl (by simp [length_costRow, hL])
  have hlab (l : ℕ) (hl : l < L.length) : L[l] < n := by
    obtain ⟨e, he, h | h⟩ := mem_labels.mp (List.getElem_mem hl) <;> rw [h] <;>
      have := hinc e he <;> omega
  -- Each listed edge joins two adjacent vertices.
  have hedge (c : ℕ) (hc : c < es.length) :
      (toGraph n bits).Adj ⟨es[c].1, (hinc _ (List.getElem_mem hc)).1.trans
        (hinc _ (List.getElem_mem hc)).2⟩ ⟨es[c].2, (hinc _ (List.getElem_mem hc)).2⟩ := by
    have h := hinc _ (List.getElem_mem hc)
    exact ⟨fun he => by simp [Fin.ext_iff] at he; omega,
      (hmem _ _ h.1 h.2).mp (List.getElem_mem hc)⟩
  constructor
  · rintro ⟨F, -, hF, hFloc, a, ha, haF, hsum⟩
    simp only [medianOf, List.length_map] at hF hFloc ha haF hsum
    -- Budget `0`: every client is served at cost `0`.
    have hzero (c : ℕ) (hc : c < es.length) :
        ((es.map (costRow es)).getD c []).getD (a.getD c 0) 0 = 0 :=
      (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hsum)) c (Finset.mem_range.mpr hc)
    -- The vertices labelling the open locations.
    let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ f ∈ F, L.getD f 0 = v
    have hcard : S.card ≤ k := by
      have h₁ : S.card ≤ (F.toFinset.image fun f => L.getD f 0).card := by
        refine Finset.card_le_card_of_injOn (fun v => (v : ℕ)) (fun v hv => ?_)
          (fun v _ w _ h => Fin.ext h)
        obtain ⟨f, hf, hfv⟩ := (Finset.mem_filter.mp hv).2
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, List.mem_toFinset.mpr hf, hfv⟩)
      exact h₁.trans (Finset.card_image_le.trans ((List.toFinset_card_le F).trans hF))
    obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq hcard (by simpa using hk)
    refine ⟨s, hs, SimpleGraph.IsVertexCover.subset (Finset.coe_subset.mpr hsub) ?_⟩
    -- An edge is covered by the label of the location that serves it.
    have cover (u v : Fin n) (huv : u < v) (hbit : adjBits n bits u v = true) :
        u ∈ S ∨ v ∈ S := by
      obtain ⟨c, hc, he⟩ := List.getElem_of_mem ((hmem _ _ huv v.isLt).mpr hbit)
      have hf := haF c hc
      have hfl : a.getD c 0 < L.length := by
        rcases hloc with h | h
        · exact h ▸ hFloc _ hf
        · subst h
          simp at hc
      have hz := hzero c hc
      rw [hrow c hc, costRow_getD_eq_zero hfl, he] at hz
      have hget : L.getD (a.getD c 0) 0 = L[a.getD c 0] := List.getD_eq_getElem _ _ hfl
      rcases hz with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf, by rw [hget, h]⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hf, by rw [hget, h]⟩)
    intro u v huv
    obtain ⟨hne, hbit⟩ := huv
    rcases lt_or_gt_of_ne hne with h | h
    · exact cover u v h hbit
    · exact (cover v u h (by rwa [adjBits, min_comm, max_comm])).symm
  · rintro ⟨s, hs, hcov⟩
    -- The cover as a set of numbers, and for each edge an end in it.
    let T : Finset ℕ := s.map Fin.valEmbedding
    have hT (c : ℕ) (hc : c < es.length) : es[c].1 ∈ T ∨ es[c].2 ∈ T := by
      rcases hcov (hedge c hc) with h | h
      · exact Or.inl (Finset.mem_map_of_mem _ h)
      · exact Or.inr (Finset.mem_map_of_mem _ h)
    let pick : ℕ → ℕ := fun c =>
      if (es.getD c (0, 0)).1 ∈ T then (es.getD c (0, 0)).1 else (es.getD c (0, 0)).2
    have hpick (c : ℕ) (hc : c < es.length) :
        pick c ∈ T ∧ pick c ∈ L ∧ (pick c = es[c].1 ∨ pick c = es[c].2) := by
      have hd : es.getD c (0, 0) = es[c] := List.getD_eq_getElem _ _ hc
      have hm₁ : es[c].1 ∈ L := mem_labels.mpr ⟨_, List.getElem_mem hc, Or.inl rfl⟩
      have hm₂ : es[c].2 ∈ L := mem_labels.mpr ⟨_, List.getElem_mem hc, Or.inr rfl⟩
      simp only [pick, hd]
      split_ifs with h
      · exact ⟨h, hm₁, Or.inl rfl⟩
      · exact ⟨(hT c hc).resolve_left h, hm₂, Or.inr rfl⟩
    -- Open the first location of every cover vertex that labels one.
    let F : List ℕ := ((T.filter fun v => v ∈ L).toList).map fun v => L.idxOf v
    have hFmem (v : ℕ) (hv : v ∈ T) (hvL : v ∈ L) : L.idxOf v ∈ F :=
      List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hv, hvL⟩), rfl⟩
    refine ⟨F, ?_, ?_, ?_, (List.range es.length).map fun c => L.idxOf (pick c), ?_, ?_, ?_⟩
    · refine (Finset.nodup_toList _).map_on fun v hv w _ h => ?_
      exact (List.idxOf_inj (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2).mp h
    · simp only [medianOf, F, List.length_map, Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (by simp [T, hs])
    · intro f hf
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
      have hvL := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2
      rcases hloc with h | h
      · simp only [medianOf]
        rw [h]
        exact List.idxOf_lt_length_iff.mpr hvL
      · simp [L, labels, h] at hvL
    · simp [medianOf]
    · intro c hc
      simp only [medianOf, List.length_map] at hc
      rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
      exact hFmem _ (hpick c hc).1 (hpick c hc).2.1
    · simp only [medianOf, List.length_map, Nat.le_zero]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hc' := Finset.mem_range.mp hc
      have hpl : L.idxOf (pick c) < L.length := List.idxOf_lt_length_iff.mpr (hpick c hc').2.1
      rw [hrow c hc', List.getD_eq_getElem ((List.range es.length).map fun c => L.idxOf (pick c))
        0 (by simpa using hc'), List.getElem_map, List.getElem_range, costRow_getD_eq_zero hpl,
        List.getElem_idxOf hpl]
      exact (hpick c hc').2.2

/-! ### Polynomial time -/

-- A parsed VERTEX COVER instance `(n, E, k, _)` with `k ≤ n` goes to the instance of clients
-- and locations. For larger `k` there is no vertex cover of exactly `k` vertices, and the output
-- is `bad`, whose rows have different lengths.
private def bad : KMedianInstance := ([[0], []], 0, 0)

private def kmOf (p : ℕ × List (ℕ × ℕ) × ℕ × ℕ) : KMedianInstance :=
  if p.2.2.1 ≤ p.1 then medianOf p.2.2.1 p.2.1 else bad

private theorem polyKmOf : PolyRaw kmOf := by
  have hn : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.1) := PolyRaw.fst
  have hes : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hk : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst
  -- The labels, from the edge list in the context.
  have hq : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => q.1.2.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
  have hlab : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => labels q.1.2.1) :=
    PolyRaw.listFlatMap (h := fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => q.1.2.1)
      (f := fun (_ : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) => [e.1, e.2]) hq
      (PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
        (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))
  -- One cost entry, from the label `v` and the edge `e`.
  have hentry : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (r.2 = r.1.2.1) || decide (r.2 = r.1.2.2) then 0 else 1) := by
    have hv : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.2) :=
      PolyRaw.snd
    have he₁ : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.2.1) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
    have he₂ : PolyRaw (fun r : ((ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => r.1.2.2) :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
    exact PolyRaw.ite (PolyRaw.boolOp (· || ·) (PolyRaw.comp (PolyRaw.pair hv he₁) PolyRaw.natEq)
      (PolyRaw.comp (PolyRaw.pair hv he₂) PolyRaw.natEq)) (PolyRaw.const 0) (PolyRaw.const 1)
  have hrows : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1.map (costRow p.2.1)) := by
    have hcost : PolyRaw (fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) =>
        costRow q.1.2.1 q.2) :=
      (PolyRaw.listMap (h := fun q : (ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (ℕ × ℕ) => labels q.1.2.1)
        (f := fun q v => if decide (v = q.2.1) || decide (v = q.2.2) then 0 else 1)
        hlab hentry).congr fun q => by
          simp only [costRow, Bool.or_eq_true, decide_eq_true_eq]
    exact PolyRaw.listMap (h := fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => p.2.1)
      (f := fun p e => costRow p.2.1 e) hes hcost
  have hmedian : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => medianOf p.2.2.1 p.2.1) :=
    PolyRaw.pair hrows (PolyRaw.pair hk (PolyRaw.const 0))
  have htest : PolyRaw (fun p : ℕ × List (ℕ × ℕ) × ℕ × ℕ => !decide (p.1 < p.2.2.1)) :=
    PolyRaw.boolOp (fun u _ => !u) (PolyRaw.comp (PolyRaw.pair hn hk) PolyRaw.natLt)
      (PolyRaw.comp (PolyRaw.pair hn hk) PolyRaw.natLt)
  refine (PolyRaw.ite htest hmedian (PolyRaw.const bad)).congr fun p => ?_
  simp only [kmOf, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]

/-! ### The reduction -/

-- The map on bit strings: the parse of the CLIQUE-to-DENSEST-k-SUBGRAPH conversion goes
-- through `kmOf`, and input that does not parse goes to `bad`.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) (cliqueToDensest x)).elim bad kmOf)

private theorem polyReduce : IsPolyTime reduce := by
  have hpair : PolyCanonical (ℕ × ℕ) := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpairD : FrameLoop.PolyDecodable (ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  have hdec := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hpair) hpair))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list hpairD) hpairD))
    polyKmOf bad
  exact (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
    hdec).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem bad_rejected : kMedianDec (bitEncode bad) = false := by
  simp [kMedianDec, bitDecode_bitEncode, bad, WellFormed]

-- Input that is not a graph instance with one bit per vertex pair goes to `bad`.
private theorem reduce_of_eq_nil {x : List Bool} (h : cliqueToDensest x = []) :
    reduce x = bitEncode bad := by
  rw [reduce, h]
  rfl

-- With `k ≤ n`, the cover question and the median question have the same answer.
private theorem kMedianDec_medianOf {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    kMedianDec (bitEncode (medianOf k (edgesOfBits n bits))) = true ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  have hwf : WellFormed (medianOf k (edgesOfBits n bits)) := by
    intro r hr r' hr'
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hr'
    rw [length_costRow, length_costRow]
  simp only [kMedianDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right hwf]
  exact feasible_iff (fun e he => edge_increasing he) (fun u v huv hv => mem_edges hb huv hv) hk

private theorem reduce_correct (x : List Bool) : vertexCoverDec x = kMedianDec (reduce x) := by
  cases hx : decodeKG x with
  | none =>
    rw [reduce_of_eq_nil (by simp [cliqueToDensest, hx]), bad_rejected]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    swap
    · rw [reduce_of_eq_nil (by simp [cliqueToDensest, hb]), bad_rejected]
      exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1
    have hy : reduce (encodeKG k n bits) =
        bitEncode (kmOf (n, edgesOfBits n bits, k, k.choose 2)) := by
      simp [reduce, cliqueToDensest, hb]
    rw [hy, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    by_cases hk : k ≤ n
    · simpa only [kmOf, hk, ↓reduceIte] using (kMedianDec_medianOf hb hk).symm
    · simp only [kmOf, hk, ↓reduceIte, bad_rejected, Bool.false_eq_true, iff_false]
      rintro ⟨s, rfl, -⟩
      exact hk (by simpa using s.card_le_univ)

/-- **SAT reduces to k-MEDIAN (GENERALIZED, NONMETRIC).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: O. Kariv and S. L. Hakimi, "An algorithmic approach to
network location problems. II: The p-medians", SIAM Journal on Applied Mathematics 37 (1979),
539-560. -/
public theorem satDec_polyManyOneRed_kMedian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kMedianDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.KMedian
