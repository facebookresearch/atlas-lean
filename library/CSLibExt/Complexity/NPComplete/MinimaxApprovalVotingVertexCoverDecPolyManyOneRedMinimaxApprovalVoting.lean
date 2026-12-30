/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Clique

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

@[expose] public section

/-!
# VERTEX COVER reduces to MINIMAX APPROVAL VOTING

`vertexCoverDec_polyManyOneRed_minimaxApprovalVoting` assigns each edge a vote approving
its endpoints and sets the distance bound equal to the committee size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

section Helpers

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)
open Computability (encodeNat decodeNat)

private abbrev Bits := List Bool

private def vote (n : ℕ) (e : ℕ × ℕ) : Bits :=
  (List.range n).map fun j => decide (j = e.1 ∨ j = e.2)

private def election (k n : ℕ) (bits : Bits) : MinimaxApprovalVotingInstance :=
  (n, (edgesOfBits n bits).map (vote n), k, k)

-- Missing both endpoints makes the mismatch set strictly larger than the committee.
-- Hitting one lets us exchange that endpoint for at most one new mismatch.
private lemma distance {n : ℕ} (s : Fin n → Bool) (a b : Fin n) :
    hammingDist s (fun j => (vote n (a.val, b.val)).getD j false) ≤
      (Finset.univ.filter fun j => s j = true).card ↔ s a = true ∨ s b = true := by
  let S := Finset.univ.filter fun j : Fin n => s j = true
  let D := Finset.univ.filter fun j : Fin n => s j ≠ (vote n (a.val, b.val)).getD j false
  change D.card ≤ S.card ↔ _
  have hs (j : Fin n) : j ∈ S ↔ s j = true := by simp [S]
  have hd (j : Fin n) : j ∈ D ↔ s j ≠ decide (j = a ∨ j = b) := by
    have hj : j.val < (vote n (a.val, b.val)).length := by simp [vote]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, List.getD_eq_getElem _ _ hj]
    simp [vote, Fin.ext_iff]
  constructor
  · intro h
    by_contra! miss
    have sub : S ⊂ D := by
      constructor
      · intro j hj
        have hj' := (hs j).mp hj
        have hja : j ≠ a := by rintro rfl; simp_all
        have hjb : j ≠ b := by rintro rfl; simp_all
        simp [hd, hj', hja, hjb]
      · intro hds
        have ha := (hs a).mp (hds (by simp [hd, miss.1]))
        simp_all
    exact (Finset.card_lt_card sub).not_ge h
  · have bound (u v : Fin n) (hu : s u = true)
        (he : ∀ j, (j = a ∨ j = b) ↔ (j = u ∨ j = v)) : D.card ≤ S.card := by
      have sub : insert u D ⊆ insert v S := by
        intro j
        simp only [Finset.mem_insert, hs, hd, he]
        by_cases h : j = u
        · simp [h, hu]
        by_cases h' : j = v <;> simp [h, h']
      have hout : u ∉ D := by simp [hd, he, hu]
      have h := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem hout] at h
      have := Finset.card_insert_le v S
      omega
    exact fun h => h.elim (fun ha => bound a b ha fun _ => Iff.rfl)
      (fun hb => bound b a hb fun _ => or_comm)

private lemma election_correct (k n : ℕ) (bits : Bits) (hl : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) =
      minimaxApprovalVotingDec (bitEncode (election k n bits)) := by
  apply Bool.eq_iff_iff.mpr
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl, minimaxApprovalVotingDec,
    bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  simp only [MinimaxApprovalVotingFeasible, election]
  constructor
  · rintro ⟨S, hk, cover⟩
    refine ⟨?_, fun j => decide (j ∈ S), ?_, ?_⟩
    · intro v hv
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
      simp [vote]
    · refine Eq.trans (congrArg Finset.card ?_) hk
      ext j
      exact ⟨fun h => of_decide_eq_true (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true h⟩⟩
    · intro v hv
      obtain ⟨⟨i, j⟩, he, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hij, hj⟩ := edge_increasing he
      let a : Fin n := ⟨i, hij.trans hj⟩
      let b : Fin n := ⟨j, hj⟩
      have ha : (toGraph n bits).Adj a b :=
        ⟨fun h => hij.ne (congrArg Fin.val h), (mem_edges hl hij hj).mp he⟩
      have d := (distance (fun x => decide (x ∈ S)) a b).mpr (by simpa using cover ha)
      simpa [hk] using d
  · rintro ⟨_, s, hk, near⟩
    change Fin n → Bool at s
    refine ⟨Finset.univ.filter fun j : Fin n => s j = true, hk, ?_⟩
    have hit (a b : Fin n) (lt : a.val < b.val) (ha : (toGraph n bits).Adj a b) :
        s a = true ∨ s b = true := by
      apply (distance s a b).mp
      refine le_trans ?_ hk.ge
      exact near _ (List.mem_map_of_mem ((mem_edges hl lt b.isLt).mpr ha.2))
    intro a b ha
    apply Or.imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => ha.ne (Fin.ext h)) with h | h
    · exact hit a b h ha
    · exact (hit b a h ha.symm).symm

-- Keep the second unary field as the loop bound for the candidates.
private def step : Option Bool → Bool → Option Bool × Bits
  | none, _ => (none, [])
  | some false, b => (some (!b), [])
  | some true, true => (some true, [false])
  | some true, false => (none, [])

private def width := scan step (fun _ => []) (some false)

private lemma width_eq (k n : ℕ) (bits : Bits) :
    width (encodeKG k n bits) = List.replicate n false := by
  have stop : scan step (fun _ => []) none bits = [] := by
    induction bits with
    | nil => rfl
    | cons _ _ ih => exact ih
  have count : scan step (fun _ => []) (some true) (List.replicate n true ++ false :: bits) =
      List.replicate n false := by
    induction n with
    | zero => exact stop
    | succ n ih => simpa [List.replicate_succ, scan, step] using ih
  induction k with
  | zero => exact count
  | succ k ih => simpa [width, encodeKG, List.replicate_succ, scan, step] using ih

private lemma polyIndex : IsPolyTime fun x : Bits => encodeNat (firstFrame x).length := by
  have h := polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
  have unframe (w : Bits) : firstFrame (delimit w) = w := by
    simpa using firstFrame_delimit w []
  simpa only [Function.comp_def, unframe] using h.comp polyFirstFrame

-- The graph converter validates the pair count and frames the increasing edges.
-- Its extra density threshold is discarded.
private def edges (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))

private def endpoints (x : Bits) (i : ℕ) :=
  let p := frameAt (encodeNat i) (edges x)
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def ballots (x : Bits) :=
  (List.range (frameMarks (edges x)).length).flatMap fun i =>
    delimit (bitEncode (vote (width x).length (endpoints x i)))

private lemma polyBallots : IsPolyTime ballots := by
  have hw : IsPolyTime width := polyScan _ _ _
  have he : IsPolyTime edges :=
    (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have unary {f : Bits → Bits} (h : IsPolyTime f) :
      IsPolyTime fun x => List.replicate (f x).length false := by
    simpa [Function.comp_def] using h.comp (polySize Polynomial.X)
  unfold ballots
  apply polyFlatMapRange (unary (he.comp hm))
  apply IsPolyTime.comp _ polyDelimit
  apply IsPolyTime.comp _ MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  simp only [vote, List.map_eq_flatMap]
  apply polyFlatMapRange (unary (polyAfterFrame.comp hw))
  have hp := polyAfterFrame.comp (polyFrameAt polyIndex (polyAfterFrame.comp he))
  have h₁ := polyNatEq polyIndex (hp.comp polyFirstFrame)
  have h₂ := polyNatEq polyIndex (hp.comp polyAfterFrame)
  have h := polyIte h₁ (polyConst [true]) (polyIte h₂ (polyConst [true]) (polyConst [false]))
  convert h using 2 with s
  simp only [Function.comp_apply, endpoints, Computability.decode_encodeNat, decide_eq_true_eq]
  split_ifs <;> simp_all

private def reduce (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let k := firstFrame (afterFrame (afterFrame y))
  if y.isEmpty then [] else delimit (firstFrame y) ++
    (delimit (ballots x) ++ (delimit k ++ k))

private lemma polyReduce : IsPolyTime reduce := by
  have hy := isPolyTime_cliqueToDensest
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyPack (hy.comp polyFirstFrame) (polyPack polyBallots (polyPack hk hk)))

private lemma reduce_eq (k n : ℕ) (bits : Bits) (hl : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) = bitEncode (election k n bits) := by
  let x := encodeKG k n bits
  let es := edgesOfBits n bits
  have hy : cliqueToDensest x = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [x, cliqueToDensest, decodeKG_encodeKG, hl, ↓reduceIte]
    rfl
  have hn : (cliqueToDensest x).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  have he : edges x = bitEncode es := by simp [edges, hy]
  have hm : (frameMarks (edges x)).length = es.length := by
    rw [he]
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have hp (i : ℕ) (hi : i < es.length) : endpoints x i = es[i] := by
    have hf : frameAt (encodeNat i) (edges x) = delimit (encodeNat es[i].1) ++
        encodeNat es[i].2 := by
      rw [he]
      change frameAt _ ((es.map bitEncode).map delimit).flatten = _
      simp only [frameAt, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      rfl
    simp [endpoints, hf, Computability.decode_encodeNat]
  have hv : ballots x = bitEncode (es.map (vote n)) := by
    unfold ballots
    rw [hm, show (width x).length = n by simp [x, width_eq]]
    change _ = (((es.map (vote n)).map bitEncode).map delimit).flatten
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range]
      rw [hp i (by simpa using hi)]
  change reduce x = _
  simp only [reduce, hn, Bool.false_eq_true, ↓reduceIte]
  simp only [hy, firstFrame_delimit,
    afterFrame_delimit, hv]
  rfl

private lemma correct (x : Bits) : vertexCoverDec x = minimaxApprovalVotingDec (reduce x) := by
  have reject (h : cliqueToDensest x = []) : minimaxApprovalVotingDec (reduce x) = false := by
    rw [show reduce x = [] by simp [reduce, h]]
    rfl
  match h : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, h])]
    exact kgDec_of_decodeKG_eq_none h
  | some (k, n, bits) =>
    have hx := decodeKG_eq_some_iff.mp h
    subst x
    by_cases hl : bits.length = (pairs n).length
    · rw [reduce_eq k n bits hl]
      exact election_correct k n bits hl
    · rw [reject (by simp [cliqueToDensest, hl])]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true]
      simp [hl]

end Helpers

/-- **VERTEX COVER reduces to MINIMAX APPROVAL VOTING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: LeGrand (2004); LeGrand, Markakis and Mehta (2007); problem
as defined by Cygan, Kowalik, Socała and Sornat (2017). -/
public theorem vertexCoverDec_polyManyOneRed_minimaxApprovalVoting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec minimaxApprovalVotingDec
    := ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
