/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to MINIMUM TEST SET

We reduce via VERTEX COVER, using one pair of elements per edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSet

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open DensestKSubgraph (DensestKSubgraphInstance)

private abbrev Edges := List (ℕ × ℕ)

-- List vertices by occurrence, so the map never enumerates a binary vertex bound.
private def endpoints (es : Edges) := es.flatMap fun e => [e.1, e.2]

private def incident (es : Edges) (v : ℕ) : List ℕ :=
  (es.zipIdx.filter fun p => decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd

-- The last element, 2m, lies in no test. Distinguishing it from m+i forces [i, m+i].
-- Only the tests of the endpoints of edge i can then distinguish i from m+i.
private def target (es : Edges) (k : ℕ) : MinimumTestSetInstance :=
  let m := es.length
  (m + m + 1, ((List.range m).map fun i => [i, m + i]) ++
    (endpoints es).map (incident es), m + k)

private theorem mem_incident {es : Edges} {v i : ℕ} :
    i ∈ incident es v ↔ ∃ h : i < es.length, es[i].1 = v ∨ es[i].2 = v := by
  simp only [incident, List.mem_map, List.mem_filter, and_assoc, List.exists_mem_zipIdx',
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hv, rfl⟩
    exact ⟨hj, hv⟩
  · rintro ⟨hi, hv⟩
    exact ⟨i, hi, hv, rfl⟩

private theorem not_incident {es : Edges} (v : ℕ) {i : ℕ} (hi : es.length ≤ i) :
    i ∉ incident es v := fun h => (mem_incident.mp h).elim fun h' _ => hi.not_gt h'

private theorem target_wellFormed (es : Edges) (k : ℕ) : WellFormed (target es k) := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have := List.mem_range.mp hi
    refine ⟨?_, ?_⟩
    · rw [List.nodup_cons, List.mem_singleton]
      exact ⟨by omega, List.nodup_singleton _⟩
    · intro x hx
      change x < es.length + es.length + 1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
    refine ⟨(List.nodup_zipIdx_map_snd es).sublist (List.filter_sublist.map _), ?_⟩
    intro i hi
    obtain ⟨hlt, _⟩ := mem_incident.mp hi
    change i < es.length + es.length + 1
    omega

private theorem cover_of_tests {es : Edges} {k : ℕ} (h : MinimumTestSetFeasible (target es k)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  obtain ⟨T, ht, hlen, sep⟩ := h
  simp only [target] at ht hlen sep
  obtain ⟨A, B, rfl, ha, hb⟩ := List.sublist_append_iff.mp ht
  obtain ⟨js, hjs, rfl⟩ := List.sublist_map_iff.mp ha
  obtain ⟨vs, _, rfl⟩ := List.sublist_map_iff.mp hb
  have forced : List.range es.length ⊆ js := by
    intro i hi
    have hi' := List.mem_range.mp hi
    obtain ⟨s, hs, hd⟩ := sep (es.length + i) (by omega) (es.length + es.length)
      (by omega) (by omega)
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      have := List.mem_range.mp (hjs.subset hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rwa [show i = j by omega]
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
      exact (hd.elim (fun h => not_incident v (by omega) h.1)
        (fun h => not_incident v (by omega) h.2)).elim
  have hcost := List.nodup_range.length_le_of_subset forced
  simp only [List.length_append, List.length_map, List.length_range] at hcost hlen
  refine ⟨vs.toFinset, (List.toFinset_card_le _).trans (by omega), ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨s, hs, hd⟩ := sep i (by omega) (es.length + i) (by omega) (by omega)
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have := List.mem_range.mp (hjs.subset hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    have hm : i ∈ incident es v := hd.elim And.left fun h => (not_incident v (by omega) h.2).elim
    obtain ⟨_, h₁ | h₂⟩ := mem_incident.mp hm
    · exact .inl (List.mem_toFinset.mpr (h₁.symm ▸ hv))
    · exact .inr (List.mem_toFinset.mpr (h₂.symm ▸ hv))

private theorem tests_of_cover {es : Edges} {k : ℕ} {S : Finset ℕ} (hs : S.card ≤ k)
    (cov : ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S) : MinimumTestSetFeasible (target es k) := by
  let vs := (endpoints es).dedup.filter fun v => decide (v ∈ S)
  have hsub : vs.Sublist (endpoints es) := List.filter_sublist.trans (List.dedup_sublist _)
  have hv : vs.length ≤ k := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)]
    apply le_trans _ hs
    apply Finset.card_le_card
    intro v h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  have hit (i : ℕ) (hi : i < es.length) : ∃ v ∈ vs, i ∈ incident es v := by
    have he := List.getElem_mem hi
    rcases cov _ he with h | h
    · refine ⟨es[i].1, ?_, mem_incident.mpr ⟨hi, .inl rfl⟩⟩
      simp only [vs, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact ⟨List.mem_flatMap.mpr ⟨es[i], he, by simp⟩, h⟩
    · refine ⟨es[i].2, ?_, mem_incident.mpr ⟨hi, .inr rfl⟩⟩
      simp only [vs, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact ⟨List.mem_flatMap.mpr ⟨es[i], he, by simp⟩, h⟩
  let A := (List.range es.length).map fun i => [i, es.length + i]
  let B := vs.map (incident es)
  refine ⟨A ++ B, (hsub.map (incident es)).append_left A, by simpa [A, B, target] using hv, ?_⟩
  intro a ha b hb hab
  change a < es.length + es.length + 1 at ha
  change b < es.length + es.length + 1 at hb
  by_contra h
  have agree (s : List ℕ) (hs : s ∈ A ++ B) : a ∈ s ↔ b ∈ s :=
    ⟨fun ha => by_contra fun hb => h ⟨s, hs, .inl ⟨ha, hb⟩⟩,
     fun hb => by_contra fun ha => h ⟨s, hs, .inr ⟨ha, hb⟩⟩⟩
  -- Two indistinguishable elements must avoid every pair, leaving only the last element.
  have avoid (i : ℕ) (hi : i < es.length) :
      a ≠ i ∧ a ≠ es.length + i ∧ b ≠ i ∧ b ≠ es.length + i := by
    have hp := agree [i, es.length + i]
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨v, hv, hm⟩ := hit i hi
    have ht := agree (incident es v) (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    have hn : es.length + i ∉ incident es v := not_incident v (by omega)
    have h₁ : a = i → b ≠ es.length + i := by rintro rfl rfl; exact hn (ht.mp hm)
    have h₂ : b = i → a ≠ es.length + i := by rintro rfl rfl; exact hn (ht.mpr hm)
    omega
  have ha' : es.length ≤ a := le_of_not_gt fun h => (avoid a h).1 rfl
  have hb' : es.length ≤ b := le_of_not_gt fun h => (avoid b h).2.2.1 rfl
  have := avoid (a - es.length)
  have := avoid (b - es.length)
  omega

private theorem target_iff {k n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    MinimumTestSetFeasible (target (edgesOfBits n bits) k) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · intro h
    obtain ⟨S, hS, cov⟩ := cover_of_tests h
    -- VERTEX COVER asks for exactly k vertices. Add arbitrary vertices if necessary.
    let U := Finset.univ.filter fun v : Fin n => v.val ∈ S
    have hu : U.card ≤ S.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ hv => (Finset.mem_filter.mp hv).2) Fin.val_injective.injOn
    obtain ⟨s, hus, _, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U)
      (hu.trans hS) (by simpa using hk)
    have keep (v : Fin n) (hv : v.val ∈ S) : v ∈ s :=
      hus (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    refine ⟨s, hs, ?_⟩
    intro u v ha
    rcases lt_or_gt_of_ne ha.ne with huv | hvu
    · exact (cov _ ((mem_edges hb huv v.isLt).mpr ha.2)).imp (keep u) (keep v)
    · exact (cov _ ((mem_edges hb hvu u.isLt).mpr ha.symm.2)).symm.imp (keep u) (keep v)
  · rintro ⟨s, hs, h⟩
    apply tests_of_cover (S := s.map Fin.valEmbedding) (by simp [hs])
    intro e he
    obtain ⟨hlt, hv⟩ := edge_increasing he
    let u : Fin n := ⟨e.1, hlt.trans hv⟩
    let v : Fin n := ⟨e.2, hv⟩
    have ha : (toGraph n bits).Adj u v :=
      ⟨ne_of_lt (show u < v from hlt), (mem_edges hb hlt hv).mp he⟩
    exact (h ha).imp (Finset.mem_map' Fin.valEmbedding).mpr (Finset.mem_map' Fin.valEmbedding).mpr

/-! ### Computing the tests on canonical encodings -/

private theorem polyIncident : PolyRaw (fun p : Edges × ℕ => incident p.1 p.2) := by
  let pick (p : Edges × ℕ) (q : (ℕ × ℕ) × ℕ) :=
    if decide (q.1.1 = p.2) || decide (q.1.2 = p.2) then [q.2] else []
  have hp : PolyRaw (fun x : (Edges × ℕ) × (ℕ × ℕ) × ℕ => pick x.1 x.2) := by
    have hv : PolyRaw (fun x : (Edges × ℕ) × (ℕ × ℕ) × ℕ => x.1.2) :=
      PolyRaw.comp PolyRaw.fst PolyRaw.snd
    have he : PolyRaw (fun x : (Edges × ℕ) × (ℕ × ℕ) × ℕ => x.2.1) := PolyRaw.snd_fst
    exact PolyRaw.ite (PolyRaw.boolOp (· || ·)
      (((he.comp PolyRaw.fst).pair hv).comp PolyRaw.natEq)
      (((he.comp PolyRaw.snd).pair hv).comp PolyRaw.natEq))
      (PolyRaw.singleton PolyRaw.snd_snd) PolyRaw.nil
  refine (PolyRaw.listFlatMapIdx (f := pick) PolyRaw.fst hp).congr fun p => ?_
  rw [incident, ← List.filterMap_eq_filter, List.map_filterMap, List.filterMap_eq_flatMap_toList]
  congr 1
  funext q
  unfold pick
  split <;> simp_all

private theorem polyTests : PolyRaw (fun es : Edges => (endpoints es).map (incident es)) := by
  have hv : PolyRaw endpoints := PolyRaw.listFlatMap (h := fun es : Edges => es)
    (f := fun _ (e : ℕ × ℕ) => [e.1, e.2]) PolyRaw.id
    (PolyRaw.cons PolyRaw.snd_fst (PolyRaw.singleton PolyRaw.snd_snd))
  exact PolyRaw.listMap (f := incident) hv polyIncident

private theorem polyTarget : PolyRaw (fun p : Edges × ℕ => target p.1 p.2) := by
  have hA : PolyRaw (fun es : Edges => (List.range es.length).map fun i => [i, es.length + i]) :=
    PolyRaw.listMap (f := fun es i => [i, es.length + i]) PolyRaw.rangeLength
      (PolyRaw.cons PolyRaw.snd (PolyRaw.singleton
        (PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst PolyRaw.length) PolyRaw.snd)))
  have hm : PolyRaw (fun p : Edges × ℕ => p.1.length) := PolyRaw.comp PolyRaw.fst PolyRaw.length
  exact ((hm.natAdd hm).comp PolyRaw.succ).pair
    ((PolyRaw.comp PolyRaw.fst (hA.append polyTests)).pair (hm.natAdd PolyRaw.snd))

-- Reuse the validated edge list and exact size from the Karp graph converter.
-- Both a bad table and an impossible size request give a fixed no-instance.
private def reject : MinimumTestSetInstance := (2, [], 0)

private def convertGraph (p : DensestKSubgraphInstance) : MinimumTestSetInstance :=
  if p.1 < p.2.2.1 then reject else target p.2.1 p.2.2.1

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (cliqueToDensest x)).elim reject convertGraph)

private theorem polyReduce : IsPolyTime reduce := by
  have hk : PolyRaw (fun p : DensestKSubgraphInstance => p.2.2.1) :=
    PolyRaw.comp PolyRaw.snd_snd PolyRaw.fst
  have hc : PolyRaw convertGraph := by
    refine (PolyRaw.ite ((PolyRaw.fst.pair hk).comp PolyRaw.natLt) (PolyRaw.const reject)
      ((PolyRaw.snd_fst.pair hk).comp polyTarget)).congr fun p => ?_
    simp [convertGraph]
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) hc reject
  exact (isPolyTime_cliqueToDensest.comp h).comp polyEncode

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = minimumTestSetDec (reduce x) := by
  have hno : minimumTestSetDec (bitEncode reject) = false := by
    rw [Bool.eq_false_iff, ne_eq, minimumTestSetDec, bitDecode_bitEncode]
    simp only [decide_eq_true_eq]
    rintro ⟨_, T, hT, _, sep⟩
    obtain ⟨s, hs, _⟩ := sep 0 (by decide) 1 (by decide) (by decide)
    exact List.not_mem_nil (hT.subset hs)
  have hbad : bitDecode (α := DensestKSubgraphInstance) [] = none := rfl
  unfold reduce cliqueToDensest vertexCoverDec
  cases hx : decodeKG x with
  | none => simp only [hbad, Option.elim_none, hno, kgDec_of_decodeKG_eq_none hx]
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff.mp hx, Bool.eq_iff_iff, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ↓reduceIte, bitDecode_bitEncode, Option.elim_some, convertGraph]
      by_cases hk : n < k
      · simp only [ite_eq_left hk, hno, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, _⟩
        exact hk.not_ge (by simpa [hs] using s.card_le_univ)
      · rw [ite_eq_right hk]
        simp only [minimumTestSetDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right (target_wellFormed _ _), target_iff hb (not_lt.mp hk)]
    · simp [hb, hbad, hno]

/-- **SAT reduces to MINIMUM TEST SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM TEST COLLECTION; A. De Bonis, L. Gargano, and U. Vaccaro,
"Generalized framework for test set problems" (1997). -/
public theorem satDec_polyManyOneRed_minimumTestSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumTestSetDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans ⟨reduce, polyReduce, reduce_correct⟩))

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
