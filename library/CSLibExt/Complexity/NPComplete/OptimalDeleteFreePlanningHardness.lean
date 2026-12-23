/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs
import CSLibExt.Complexity.NPComplete.TriangleQueryResilienceHardness
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Enum

/-!
# SAT reduces to optimal delete-free planning

The decision problem asks for a plan of at most `K` actions reaching every goal atom.
The reduction uses only instances with empty initial state and no preconditions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Edges := List (ℕ × ℕ)

-- The atom for an edge is its position, even if the edge list has repetitions.
private def incident (es : Edges) (v : ℕ) : List ℕ :=
  es.zipIdx.flatMap fun p =>
    if decide (p.1.1 = v) || decide (p.1.2 = v) then [p.2] else []

private def actions (N : ℕ) (es : Edges) : List (List ℕ × List ℕ) :=
  (List.range N).map fun v => ([], incident es v)

private def planning (N : ℕ) (es : Edges) (k : ℕ) : OptimalDeleteFreePlanningInstance :=
  (actions N es, [], List.range es.length, k)

private theorem mem_incident {es : Edges} {i : ℕ} (hi : i < es.length) (v : ℕ) :
    i ∈ incident es v ↔ es[i].1 = v ∨ es[i].2 = v := by
  rw [incident, List.mem_flatMap, List.exists_mem_zipIdx']
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hm⟩
    split at hm
    · obtain rfl := List.mem_singleton.mp hm
      assumption
    · contradiction
  · intro h
    exact ⟨i, hi, by simp [h]⟩

private theorem run_actions (N : ℕ) (es : Edges) (S : Finset ℕ)
    (p : List (Fin (actions N es).length)) :
    ∃ T, result (actions N es) S p = some T ∧ ∀ i (hi : i < es.length),
      i ∈ T ↔ i ∈ S ∨ es[i].1 ∈ p.map Fin.val ∨ es[i].2 ∈ p.map Fin.val := by
  induction p generalizing S with
  | nil => exact ⟨S, rfl, by simp⟩
  | cons a p ih =>
    have ha : (actions N es)[a] = ([], incident es a.val) := by
      change (actions N es)[a.val] = _
      simp [actions]
    obtain ⟨T, ht, hm⟩ := ih (S ∪ (incident es a.val).toFinset)
    refine ⟨T, ?_, fun i hi => ?_⟩
    · simpa [result, ha, applyAction] using ht
    · rw [hm i hi]
      simp only [Finset.mem_union, List.mem_toFinset, mem_incident hi, List.map_cons,
        List.mem_cons, or_assoc, or_left_comm]

private theorem planning_iff {N : ℕ} {es : Edges} (k : ℕ)
    (hN : ∀ e ∈ es, e.1 < N ∧ e.2 < N) :
    OptimalDeleteFreePlanningFeasible (planning N es k) ↔
      ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  change (∃ p : List (Fin (actions N es).length), p.length ≤ k ∧
    ∃ T, result (actions N es) [].toFinset p = some T ∧ (List.range es.length).toFinset ⊆ T) ↔ _
  simp only [List.toFinset_nil]
  constructor
  · rintro ⟨p, hp, T, hr, hg⟩
    obtain ⟨U, hu, hm⟩ := run_actions N es ∅ p
    obtain rfl := Option.some.inj (hr.symm.trans hu)
    refine ⟨(p.map Fin.val).toFinset, (List.toFinset_card_le _).trans (by simpa using hp), ?_⟩
    rw [List.forall_mem_iff_getElem]
    intro i hi
    simpa using (hm i hi).mp (hg (List.mem_toFinset.mpr (List.mem_range.mpr hi)))
  · rintro ⟨s, hs, hc⟩
    let t := Finset.univ.filter fun v : Fin (actions N es).length => v.val ∈ s
    have ht : t.card ≤ s.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ h => (Finset.mem_filter.mp h).2) Fin.val_injective.injOn
    have take (v : ℕ) (hv : v < N) (h : v ∈ s) : v ∈ t.toList.map Fin.val := by
      refine List.mem_map.mpr ⟨⟨v, by simpa [actions] using hv⟩, ?_, rfl⟩
      simpa [t] using h
    obtain ⟨T, hr, hm⟩ := run_actions N es ∅ t.toList
    refine ⟨t.toList, by simpa using ht.trans hs, T, hr, ?_⟩
    intro i hi
    have hi' := List.mem_range.mp (List.mem_toFinset.mp hi)
    have he := List.getElem_mem hi'
    exact (hm i hi').mpr (Or.inr ((hc _ he).imp (take _ (hN _ he).1) (take _ (hN _ he).2)))

-- The unary vertex count is bounded by the input length. Extra actions add nothing.
private def convert (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (planning x.length (edgesOfBits n bits) k)
    else []

private theorem convert_correct (x : List Bool) :
    vertexCoverDec x = optimalDeleteFreePlanningDec (convert x) := by
  have reject : optimalDeleteFreePlanningDec [] = false := rfl
  unfold convert
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans reject.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    dsimp only
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · have hN : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
      rw [ite_eq_left h, and_iff_right h.1, TriangleQueryResilience.vertexCover_iff h.1 h.2]
      simp only [optimalDeleteFreePlanningDec, bitDecode_bitEncode, decide_eq_true_eq]
      refine (planning_iff k ?_).symm
      intro e he
      obtain ⟨hu, hv⟩ := edge_increasing he
      exact ⟨(hu.trans hv).trans_le hN, hv.trans_le hN⟩
    · rw [ite_eq_right h, reject]
      refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨hb, s, hs, -⟩
      exact h ⟨hb, by simpa [hs] using Finset.card_le_univ s⟩

private theorem poly_incident : PolyRaw (fun p : Edges × ℕ => incident p.1 p.2) := by
  unfold incident
  refine PolyRaw.listFlatMapIdx (h := fun p : Edges × ℕ => p.1)
    (f := fun p q => if decide (q.1.1 = p.2) || decide (q.1.2 = p.2) then [q.2] else [])
    PolyRaw.fst ?_
  have v : PolyRaw (fun p : (Edges × ℕ) × (ℕ × ℕ) × ℕ => p.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have e : PolyRaw (fun p : (Edges × ℕ) × (ℕ × ℕ) × ℕ => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  exact PolyRaw.ite (PolyRaw.boolOp Bool.or
    (((e.comp PolyRaw.fst).pair v).comp PolyRaw.natEq)
    (((e.comp PolyRaw.snd).pair v).comp PolyRaw.natEq))
    (PolyRaw.snd.comp PolyRaw.snd).singleton PolyRaw.nil

private abbrev Input := List Bool × Edges × ℕ

private theorem poly_planning : PolyRaw (fun p : Input => planning p.1.length p.2.1 p.2.2) := by
  have es : PolyRaw (fun p : Input => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have act : PolyRaw (fun p : Input => actions p.1.length p.2.1) := by
    refine PolyRaw.listMap (h := fun p : Input => List.range p.1.length)
      (f := fun p v => (([] : List ℕ), incident p.2.1 v)) (PolyRaw.fst.comp PolyRaw.rangeLength) ?_
    exact PolyRaw.nil.pair (((PolyRaw.fst.comp es).pair PolyRaw.snd).comp poly_incident)
  exact act.pair (PolyRaw.nil.pair ((es.comp PolyRaw.rangeLength).pair
    (PolyRaw.snd.comp PolyRaw.snd)))

private theorem poly_convert : IsPolyTime convert := by
  obtain ⟨F, hF, henc⟩ := poly_planning
  have hy := isPolyTime_cliqueToDensest
  have ht := hy.comp polyAfterFrame
  have he := ht.comp polyFirstFrame
  have hk := (ht.comp polyAfterFrame).comp polyFirstFrame
  have hw := (polyPack (polyEncode (α := List Bool)) (polyPack he hk)).comp hF
  have hp := polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) hk) (polyConst []) hw)
  convert hp using 2 with x
  unfold Function.comp convert cliqueToDensest
  cases hx : decodeKG x with
  | none => rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hb : bits.length = (pairs n).length
    · have hn : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
      simp only [hx, hb, true_and, ↓reduceIte, PolyRaw.encode_pair, PolyRaw.encode_nat,
        List.isEmpty_append, hn, Bool.false_and, Bool.false_eq_true, firstFrame_delimit,
        afterFrame_delimit, decode_encodeNat, decide_eq_true_eq]
      by_cases hk' : k ≤ n
      · rw [ite_eq_left hk', ite_eq_right (not_lt.mpr hk')]
        exact (henc (x, edgesOfBits n bits, k)).symm
      · rw [ite_eq_right hk', ite_eq_left (lt_of_not_ge hk')]
    · simp [hb]

/-- **SAT reduces to OPTIMAL DELETE-FREE PLANNING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bylander (1994); Hoffmann and Nebel (2001). -/
public theorem satDec_polyManyOneRed_optimalDeleteFreePlanning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec optimalDeleteFreePlanningDec := by
  apply (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
  exact ⟨convert, poly_convert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
