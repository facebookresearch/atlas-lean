/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# NP-hardness of connected gene selection

`maxConnectedKSetLogRank_npHard` follows by encoding vertex cover on a complete interaction
graph. A private patient forces one extra gene. The other early patients represent edges.
An equally large group of universally mutated patients follows them in survival order.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyEncode)
open Computability (encodeNat decodeNat decode_encodeNat)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)

-- Each of the first d patients has at most d terms in the weight correction,
-- with every denominator strictly greater than d.
private theorem early {m d : ℕ} (hm : m = d + d) {i : Fin m} (hi : i.val < d) :
    0 < logRankWeight (fun _ => true) i := by
  simp only [logRankWeight, Bool.toNat_true, Nat.cast_one, sub_pos]
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  calc
    _ < ∑ _j ∈ Finset.univ.filter (fun j : Fin m => j ≤ i), (1 : ℝ) / d := by
      apply Finset.sum_lt_sum_of_nonempty ⟨i, by simp⟩
      intro j hj
      have hji : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
      apply one_div_lt_one_div_of_lt hd
      rw [lt_sub_iff_add_lt]
      exact_mod_cast (show d + j.val < m by omega)
    _ ≤ 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_ge_eq_Iic, Fin.card_Iic]
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hd, one_mul]
      exact_mod_cast hi

private theorem fullCoverage {G : Type} {m d : ℕ} (hm : m = d + d) (hd : 0 < d)
    (M : G → Fin m → Bool) (S : Finset G)
    (ht : ∀ j : Fin m, d ≤ j.val → coverage M S j = true) :
    0 ≤ score M (fun _ => true) S ↔ ∀ j, coverage M S j = true := by
  refine ⟨fun h => ?_, fun hall => by
    rw [score_eq_zero_of_mutatedCount_eq _ _ ((mutatedCount_eq_iff _).2 hall)]⟩
  by_contra hn
  let x := coverage M S
  have hz : mutatedCount x ≠ 0 := by
    intro he
    have h0 := (mutatedCount_eq_zero_iff _).mp he ⟨d, by omega⟩
    exact Bool.false_ne_true (h0.symm.trans (ht _ le_rfl))
  have hl := lt_of_le_of_ne (mutatedCount_le x) (mt (mutatedCount_eq_iff x).mp hn)
  have hp : 0 < (mutatedCount x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hq : (mutatedCount x : ℝ) < m := by exact_mod_cast hl
  have hneg : logRank x (fun _ => true) < 0 := by
    rw [logRank_eq_sum_mul_weight, ← sum_logRankWeight (m := m) (fun _ => true)]
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have pos (j : Fin m) (hj : x j ≠ true) := early hm (lt_of_not_ge (mt (ht j) hj))
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : x j = true
      · simp [hj]
      · simpa [Bool.eq_false_iff.mpr hj] using (pos j hj).le
    · change x i ≠ true at hi
      exact ⟨i, Finset.mem_univ _, by simpa [Bool.eq_false_iff.mpr hi] using pos i hi⟩
  exact (div_neg_of_neg_of_pos hneg (Real.sqrt_pos.mpr
    (mul_pos hp (sub_pos.mpr hq)))).not_ge h

private def hit (u : ℕ) (e : ℕ × ℕ) := decide (u = e.1) || decide (u = e.2)

private def row (es : Edges) (u : ℕ) :=
  es.map (hit u) ++ List.replicate es.length true

private def cohort (n k : ℕ) (es : Edges) : KSetInstance :=
  (List.replicate (es.length + es.length) true, (List.range n).map (row es), k, false, 0, 1)

private theorem cohort_iff (n k : ℕ) (es : Edges) (he : 0 < es.length) (hk : 0 < k) :
    maxKSetLogRankDec (bitEncode (cohort n k es)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ e ∈ es, ∃ u ∈ S, hit u.val e = true := by
  let i := cohort n k es
  have hw : i.WellFormed := by simp [i, cohort, KSetInstance.WellFormed, row]
  have hc : i.censoring = fun _ => true := by
    funext j
    unfold KSetInstance.censoring
    rw [List.get_eq_getElem]
    simp [i, cohort]
  have hb : i.threshold = 0 := by simp [i, cohort, KSetInstance.threshold]
  have hm : i.numPatients = es.length + es.length := List.length_replicate
  have hgenes : i.numGenes = n := by simp [i, cohort, KSetInstance.numGenes]
  let f := finCongr hgenes
  have entry (u : Fin i.numGenes) (j : Fin i.numPatients) :
      i.mutation u j = (row es (f u).val)[j.val]?.getD false := by
    unfold KSetInstance.mutation
    rw [List.get_eq_getElem]
    change _ = (row es u.val)[j.val]?.getD false
    simp [i, cohort, List.getD_eq_getElem?_getD]
  rw [maxKSetLogRankDec_bitEncode, and_iff_right hw]
  change KSetAtLeast i.mutation i.censoring k i.threshold ↔ _
  rw [hc, hb]
  unfold KSetAtLeast
  refine f.finsetCongr.exists_congr fun S => ?_
  change _ ↔ (S.map f.toEmbedding).card = k ∧ _
  rw [Finset.card_map]
  refine and_congr_right fun hs => ?_
  have tailCov (j : Fin i.numPatients) (hj : es.length ≤ j.val) :
      coverage i.mutation S j = true := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hs.symm ▸ hk : 0 < S.card)
    simp only [coverage, decide_eq_true_eq]
    refine ⟨u, hu, ?_⟩
    rw [entry, row, List.getElem?_append_right (by simpa using hj)]
    simp [List.getElem?_replicate, show j.val - es.length < es.length by omega]
  rw [fullCoverage hm he _ _ tailCov]
  have first (j : Fin i.numPatients) (hj : j.val < es.length) :
      coverage i.mutation S j = true ↔
        ∃ u ∈ S.map f.toEmbedding, hit u.val es[j.val] = true := by
    have hl (a : ℕ) : j.val < (es.map (hit a)).length := by simpa using hj
    simp only [coverage, decide_eq_true_eq, entry, row, List.getElem?_append_left (hl _),
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      Finset.mem_map]
    constructor
    · rintro ⟨g, hg, heq⟩
      exact ⟨f g, ⟨g, hg, rfl⟩, heq⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, heq⟩
      exact ⟨g, hg, heq⟩
  constructor
  · intro h e he'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    exact (first ⟨j, by omega⟩ hj).mp (h _)
  · intro h j
    by_cases hj : j.val < es.length
    · exact (first j hj).mpr (h _ (List.getElem_mem hj))
    exact tailCov j (by omega)

private def output (n k : ℕ) (es : Edges) : Bits :=
  bitEncode (completeEdges (n + 1), cohort (n + 1) (k + 1) ((n, n) :: es))

private theorem correct {n k : ℕ} {b : Bits} (hb : b.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n b) =
      maxConnectedKSetLogRankDec (output n k (edgesOfBits n b)) := by
  let i := cohort (n + 1) (k + 1) ((n, n) :: edgesOfBits n b)
  have he := maxConnectedKSetLogRankDec_completeEdges i (Nat.succ_pos k)
  rw [show i.numGenes = n + 1 by simp [i, KSetInstance.numGenes, cohort]] at he
  rw [output, he, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  unfold i
  rw [cohort_iff _ _ _ (by simp) (by omega)]
  let lift (s : Finset (Fin n)) := insert (Fin.last n) (s.image Fin.castSucc)
  have card (s : Finset (Fin n)) : (lift s).card = s.card + 1 := by
    unfold lift
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
    simp [Fin.castSucc_ne_last]
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨lift s, by rw [card, hs], fun e h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Fin.last n, Finset.mem_insert_self _ _, by simp [hit]⟩
    obtain ⟨ha, hd⟩ := edge_increasing h
    have adj : (toGraph n b).Adj ⟨e.1, ha.trans hd⟩ ⟨e.2, hd⟩ :=
      ⟨fun h' => ha.ne (congrArg Fin.val h'), (mem_edges hb ha hd).mp h⟩
    rcases hc adj with hu | hv
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hu),
        by simp [hit]⟩
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.castSucc hv),
        by simp [hit]⟩
  · rintro ⟨S, hs, hc⟩
    let s := Finset.univ.filter fun u : Fin n => u.castSucc ∈ S
    have hl : Fin.last n ∈ S := by
      obtain ⟨u, hu, hh⟩ := hc (n, n) (by simp)
      simp only [hit, Bool.or_eq_true, decide_eq_true_eq, or_self] at hh
      rwa [← show u = Fin.last n from Fin.ext hh]
    have eq : lift s = S := by
      ext u
      cases u using Fin.lastCases with
      | last => simp [lift, hl]
      | cast v => simp [lift, s, Fin.castSucc_ne_last]
    refine ⟨s, Nat.succ.inj ((card s).symm.trans (eq ▸ hs)), ?_⟩
    have cover (u v : Fin n) (a : (toGraph n b).Adj u v) (lt : u.val < v.val) :
        u ∈ s ∨ v ∈ s := by
      obtain ⟨w, hw, hh⟩ := hc (u.val, v.val)
        (List.mem_cons_of_mem _ ((mem_edges hb lt v.isLt).mpr a.2))
      simp only [hit, Bool.or_eq_true, decide_eq_true_eq] at hh
      rcases hh with h | h
      · left
        exact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.ext h : w = u.castSucc) ▸ hw⟩)
      · right
        exact (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.ext h : w = v.castSucc) ▸ hw⟩)
    intro u v a
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne a.ne) with h | h
    · exact cover u v a h
    · exact (cover v u a.symm h).symm

/-! ### Polynomial-time construction of the matrix and complete graph -/

private theorem countCode {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime (fun x => encodeNat (a x).length) := by
  have h := ha.comp MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength
  convert h.comp polyFirstFrame using 2 with x
  simpa using (firstFrame_delimit (encodeNat (a x).length) []).symm

private theorem loop {a : Bits → Bits} (ha : IsPolyTime a) {g : Bits → ℕ → Bits}
    (hg : IsPolyTime (fun x => g (afterFrame x) (firstFrame x).length)) :
    IsPolyTime (fun x => (List.range (a x).length).flatMap (g x)) := by
  apply polyFlatMapRange _ hg
  simpa [Function.comp_def] using ha.comp (polySize Polynomial.X)

private theorem listCode {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private theorem polyComplete {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime (fun x => bitEncode (completeEdges (a x).length)) := by
  have expand (l : Edges) :
      bitEncode (l.filter fun e => e.1 < e.2) =
        l.flatMap fun e => if e.1 < e.2 then delimit (bitEncode e) else [] := by
    rw [listCode]
    induction l with
    | nil => rfl
    | cons e l ih => by_cases h : e.1 < e.2 <;> simp [h, ih]
  simp only [completeEdges, expand]
  change IsPolyTime (fun x => (List.product _ _).flatMap _)
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  apply loop ha
  apply loop (polyAfterFrame.comp ha)
  have hu := countCode (polyAfterFrame.comp polyFirstFrame)
  have hv := countCode polyFirstFrame
  have hlt := polyNatLt hu hv
  simp only [decode_encodeNat] at hlt
  simpa only [decide_eq_true_eq] using!
    polyIte hlt ((polyPack hu hv).comp polyDelimit) (polyConst [])

private theorem markLength (es : Edges) : (frameMarks (bitEncode es)).length = es.length := by
  change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem polyRepeat {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime (fun x => bitEncode (List.replicate (a x).length true)) := by
  have eq (n : ℕ) : List.replicate n true = (List.range n).map (fun _ => true) := by simp
  simp only [eq, listCode, List.flatMap_map]
  exact loop ha (g := fun _ _ => delimit (bitEncode true)) (polyConst _)

private theorem polyRow {a : Bits → Bits} {es : Bits → Edges}
    (ha : IsPolyTime a) (he : IsPolyTime (fun x => bitEncode (es x))) :
    IsPolyTime (fun x => bitEncode (row (es x) (a x).length)) := by
  let marks := fun x => frameMarks (bitEncode (es x))
  have hm : IsPolyTime marks := he.comp (polyScan marksStep (fun _ => []) false)
  let read := fun x j => frameAt (encodeNat j) (bitEncode (es x))
  let flag := fun x j => decide ((a x).length = decodeNat (firstFrame (read x j))) ||
    decide ((a x).length = decodeNat (afterFrame (read x j)))
  have eq (x : Bits) : (es x).map (hit (a x).length) =
      (List.range (marks x).length).map (flag x) := by
    unfold marks
    rw [markLength]
    apply List.ext_getElem
    · simp
    intro j hj _
    have h : j < (es x).length := by simpa using hj
    have hr : read x j = delimit (encodeNat (es x)[j].1) ++ encodeNat (es x)[j].2 := by
      change frameAt (encodeNat j) (((es x).map bitEncode).map delimit).flatten =
        bitEncode (es x)[j]
      rw [frameAt, undelimitBlocks_flatten_delimit]
      simp [decode_encodeNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp [flag, hr, hit, decode_encodeNat]
  have hp : IsPolyTime (fun x => bitEncode ((es x).map (hit (a x).length))) := by
    simp only [eq, listCode, List.flatMap_map]
    apply loop hm
    have hr := polyFrameAt (countCode polyFirstFrame) (polyAfterFrame.comp he)
    have hu := countCode (polyAfterFrame.comp ha)
    have hf := IsPolyTime.combine Bool.or (polyNatEq hu (hr.comp polyFirstFrame))
      (polyNatEq hu (hr.comp polyAfterFrame))
    simp only [decode_encodeNat] at hf
    exact (hf.comp polyEncode).comp polyDelimit
  have ht := polyRepeat hm
  simp only [marks, markLength] at ht
  have app (u v : Bits) : bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
    simp only [listCode, List.flatMap_append]
  simp only [row, app]
  exact polyAppend hp ht

private theorem polyOutput {a b : Bits → Bits} {es : Bits → Edges}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (he : IsPolyTime (fun x => bitEncode (es x))) :
    IsPolyTime (fun x => output (a x).length (b x).length (es x)) := by
  let more := fun x => false :: a x
  let ps := fun x => ((a x).length, (a x).length) :: es x
  have hn : IsPolyTime more := polyAppend (polyConst [false]) ha
  have hk := countCode (polyAppend (polyConst [false]) hb)
  have hp : IsPolyTime (fun x => bitEncode (ps x)) :=
    polyPack (polyPack (countCode ha) (countCode ha)) he
  have hm : IsPolyTime (fun x => frameMarks (bitEncode (ps x))) :=
    hp.comp (polyScan marksStep (fun _ => []) false)
  have hc := polyRepeat (polyAppend hm hm)
  simp only [List.length_append, markLength] at hc
  have hr : IsPolyTime (fun x => bitEncode ((List.range (more x).length).map (row (ps x)))) := by
    simp only [listCode (α := List Bool), List.flatMap_map]
    apply loop hn
    exact (polyRow (es := fun x => ps (afterFrame x)) polyFirstFrame
      (polyAfterFrame.comp hp)).comp polyDelimit
  exact polyPack (polyComplete hn) (polyPack hc (polyPack hr
    (polyPack hk (polyConst (bitEncode ((false, 0, 1) : Bool × ℕ × ℕ))))))

-- Read a unary field or skip it, so both loop bounds are available in unary.
private def part (skip : Bool) : Bits → Bits :=
  scan (fun front b => (front && b, if front then
    if !skip && b then [true] else [] else if skip then [b] else [])) (fun _ => []) true

private theorem part_eq (skip : Bool) (n : ℕ) (r : Bits) :
    part skip (List.replicate n true ++ false :: r) =
      if skip then r else List.replicate n true := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, part, scan]
    induction r with
    | nil => cases skip <;> rfl
    | cons b r ih => cases skip <;> simp_all [scan]
  | succ n ih => cases skip <;> simp_all [part, List.replicate_succ, scan]

private def parsedEdges (x : Bits) : Edges :=
  match decodeKG x with
  | some (_, n, b) => if b.length = (pairs n).length then edgesOfBits n b else []
  | none => []

private theorem parsedCode (x : Bits) :
    bitEncode (parsedEdges x) = firstFrame (afterFrame (cliqueToDensest x)) := by
  unfold parsedEdges cliqueToDensest
  cases decodeKG x with
  | none => rfl
  | some v =>
    obtain ⟨k, n, b⟩ := v
    by_cases h : b.length = (pairs n).length
    · simp only [h, ↓reduceIte]
      change _ = firstFrame (afterFrame (delimit (bitEncode n) ++
        (delimit (bitEncode (edgesOfBits n b)) ++ bitEncode (k, k.choose 2))))
      rw [afterFrame_delimit, firstFrame_delimit]
    · simp only [h, ↓reduceIte]
      rfl

private def reduceCover (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then [] else
    output (part false (part true x)).length (part false x).length (parsedEdges x)

private theorem polyReduce : IsPolyTime reduceCover := by
  have h := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hp (b : Bool) : IsPolyTime (part b) := polyScan _ _ _
  have he : IsPolyTime (fun x => bitEncode (parsedEdges x)) := by
    simp only [parsedCode]
    exact (h.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (h.comp polyIsEmpty) (polyConst [])
    (polyOutput (es := parsedEdges) ((hp true).comp (hp false)) (hp false) he)

private theorem reduceCover_eq (x : Bits) :
    vertexCoverDec x = maxConnectedKSetLogRankDec (reduceCover x) := by
  have reject (h : cliqueToDensest x = []) :
      maxConnectedKSetLogRankDec (reduceCover x) = false := by
    rw [show reduceCover x = [] by simp [reduceCover, h]]
    rfl
  cases hx : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, b⟩ := v
    have hx' := decodeKG_eq_some_iff.mp hx
    by_cases hb : b.length = (pairs n).length
    · have ok : (cliqueToDensest x).isEmpty = false := by
        simp only [cliqueToDensest, hx, hb, ↓reduceIte]
        change (delimit (encodeNat n) ++ bitEncode (edgesOfBits n b, k, k.choose 2)).isEmpty = _
        cases encodeNat n <;> rfl
      simp only [reduceCover, ok, Bool.false_eq_true, ↓reduceIte, parsedEdges, hx, hb]
      rw [hx', correct hb]
      simp [encodeKG, part_eq]
    · rw [reject (by simp [cliqueToDensest, hx, hb]), hx', Bool.eq_false_iff]
      simp [vertexCoverDec, kgDec_encodeKG_eq_true, hb]

end Helpers

/-- **The max connected $k$-set log-rank problem is NP-hard on general graphs** (Altieri, Hansen
and Vandin, Section 2.1). Given $m$ patients sorted by survival time with censoring indicators
$c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$ over genes $G$, an arbitrary
interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the problem asks whether
some set $S \subseteq G$ of $k$ genes whose induced subgraph $I[S]$ is connected has score
$w(S) \ge B$, with $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem, over the
canonical bitstring encoding of instances (`maxConnectedKSetLogRankDec`), is NP-hard
(`Cslib.Complexity.NPHard`). When $I$ is complete and $k \ge 1$ the problem is the max $k$-set
log-rank problem (`maxConnectedKSetLogRankDec_completeEdges`), which is NP-hard by Theorem 1.

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, the remark after the definition of the max connected
$k$-set log-rank problem. -/
public theorem maxConnectedKSetLogRank_npHard :
    Cslib.Complexity.NPHard maxConnectedKSetLogRankDec
    :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.vertexCoverDec_npHard
    ⟨reduceCover, polyReduce, reduceCover_eq⟩

end WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
