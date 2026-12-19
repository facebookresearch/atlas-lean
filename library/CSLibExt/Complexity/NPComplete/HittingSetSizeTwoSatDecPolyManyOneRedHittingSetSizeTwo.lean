/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# SAT reduces to HITTING SET with subsets of size at most two

The target is `satDec_polyManyOneRed_hittingSetSizeTwo`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private def edgeSets (n : ℕ) (bits : List Bool) : List (List ℕ) :=
  ((pairs n).filter fun p => adjBits n bits p.1 p.2).map fun p => [p.1, p.2]

private lemma mem_edgeSets {n : ℕ} {bits : List Bool} {c : List ℕ} :
    c ∈ edgeSets n bits ↔
      ∃ i j, i < j ∧ j < n ∧ adjBits n bits i j = true ∧ c = [i, j] := by
  simp only [edgeSets, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hp, hb⟩, rfl⟩
    obtain ⟨hij, hj⟩ := mem_pairs.mp hp
    exact ⟨i, j, hij, hj, hb, rfl⟩
  · rintro ⟨i, j, hij, hj, hb, rfl⟩
    exact ⟨(i, j), ⟨mem_pairs.mpr ⟨hij, hj⟩, hb⟩, rfl⟩

private def target (k n : ℕ) (bits : List Bool) : HittingSet.HittingSetInstance :=
  (n + 1, [n] :: edgeSets n bits, k + 1)

private lemma target_wellFormed {k n : ℕ} (hk : k ≤ n) (bits : List Bool) :
    WellFormed (target k n bits) := by
  change ((∀ c ∈ [n] :: edgeSets n bits, c.Nodup ∧ ∀ x ∈ c, x < n + 1) ∧
    0 < k + 1 ∧ k + 1 ≤ n + 1) ∧ ∀ c ∈ [n] :: edgeSets n bits, c.length ≤ 2
  refine ⟨⟨?_, by omega, by omega⟩, ?_⟩
  · intro c hc
    change c ∈ [n] :: edgeSets n bits at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · obtain ⟨i, j, hij, hj, _, rfl⟩ := mem_edgeSets.mp hc
      refine ⟨by simp; omega, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · intro c hc
    change c ∈ [n] :: edgeSets n bits at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · obtain ⟨i, j, _, _, _, rfl⟩ := mem_edgeSets.mp hc
      simp

private lemma cover_iff_meets (n : ℕ) (bits : List Bool) (s : Finset (Fin n)) :
    (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔
      ∀ c ∈ edgeSets n bits, ∃ x ∈ s, (x : ℕ) ∈ c := by
  constructor
  · intro hs c hc
    obtain ⟨i, j, hij, hj, hb, rfl⟩ := mem_edgeSets.mp hc
    let u : Fin n := ⟨i, by omega⟩
    let v : Fin n := ⟨j, hj⟩
    have huv : (toGraph n bits).Adj u v := ⟨fun h => hij.ne (congrArg Fin.val h), hb⟩
    rcases hs huv with hu | hv
    · exact ⟨u, hu, by simp [u]⟩
    · exact ⟨v, hv, by simp [v]⟩
  · intro hs u v huv
    have hne : u.val ≠ v.val := fun h => huv.1 (Fin.ext h)
    by_cases hlt : u.val < v.val
    · obtain ⟨x, hx, hmem⟩ := hs [u.val, v.val]
        (mem_edgeSets.mpr ⟨u.val, v.val, hlt, v.isLt, huv.2, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact Or.inl (Fin.ext h ▸ hx)
      · exact Or.inr (Fin.ext h ▸ hx)
    · have hb : adjBits n bits v.val u.val = true := by
        rw [adjBits_comm]; exact huv.2
      obtain ⟨x, hx, hmem⟩ := hs [v.val, u.val]
        (mem_edgeSets.mpr ⟨v.val, u.val, by omega, u.isLt, hb, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact Or.inr (Fin.ext h ▸ hx)
      · exact Or.inl (Fin.ext h ▸ hx)

private lemma target_feasible_iff (k n : ℕ) (bits : List Bool) :
    HittingSet.HittingSetFeasible (target k n bits) ↔
      ∃ s : Finset (Fin n), s.card ≤ k ∧
        (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  change (∃ s : Finset (Fin (n + 1)), s.card ≤ k + 1 ∧
    ∀ c ∈ [n] :: edgeSets n bits, ∃ x ∈ s, (x : ℕ) ∈ c) ↔ _
  constructor
  · rintro ⟨s, hcard, hmeet⟩
    change s.card ≤ k + 1 at hcard
    change ∀ c ∈ [n] :: edgeSets n bits, ∃ x ∈ s, (x : ℕ) ∈ c at hmeet
    have hlast : Fin.last n ∈ s := by
      obtain ⟨x, hx, hn⟩ := hmeet [n] (by simp)
      have he : x = Fin.last n := Fin.ext (by simpa using hn)
      exact he ▸ hx
    let old : Finset (Fin n) := Finset.univ.filter fun x => x.castSucc ∈ s
    have himage : old.image Fin.castSucc = s.erase (Fin.last n) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simp, (Finset.mem_filter.mp hy).2⟩
      · rintro ⟨hne, hx⟩
        have hlt : x.val < n := by
          have : x.val ≠ n := fun h => hne (Fin.ext h)
          omega
        let y : Fin n := ⟨x.val, hlt⟩
        exact ⟨y, by simp [old, y, show y.castSucc = x from Fin.ext rfl, hx], Fin.ext rfl⟩
    refine ⟨old, ?_, (cover_iff_meets n bits old).mpr ?_⟩
    · have he : old.card = (s.erase (Fin.last n)).card := by
        rw [← himage, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      rw [he, Finset.card_erase_of_mem hlast]
      omega
    · intro c hc
      obtain ⟨x, hx, hxc⟩ := hmeet c (List.mem_cons_of_mem _ hc)
      obtain ⟨i, j, hij, hj, _, rfl⟩ := mem_edgeSets.mp hc
      have hlt : x.val < n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
        rcases hxc with h | h <;> omega
      let y : Fin n := ⟨x.val, hlt⟩
      exact ⟨y, by simp [old, show y.castSucc = x from Fin.ext rfl, hx], hxc⟩
  · rintro ⟨s, hcard, hcover⟩
    let lifted := s.image Fin.castSucc
    have hlast : Fin.last n ∉ lifted := by
      simp [lifted]
    refine ⟨insert (Fin.last n) lifted, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hlast, Finset.card_image_of_injective _
        (Fin.castSucc_injective n)]
      omega
    · intro c hc
      change c ∈ [n] :: edgeSets n bits at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨Fin.last n, by simp, by simp⟩
      · obtain ⟨x, hx, hxc⟩ := (cover_iff_meets n bits s).mp hcover c hc
        exact ⟨x.castSucc, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), hxc⟩

private lemma exact_cover_iff {k n : ℕ} (hk : k ≤ n) (bits : List Bool) :
    (∃ s : Finset (Fin n), s.card = k ∧
      (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
    (∃ s : Finset (Fin n), s.card ≤ k ∧
      (toGraph n bits).IsVertexCover (s : Set (Fin n))) := by
  classical
  constructor
  · rintro ⟨s, hs, hc⟩
    exact ⟨s, hs.le, hc⟩
  · rintro ⟨s, hs, hc⟩
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    exact ⟨t, ht, hc.subset (by simpa using hst)⟩

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Computability

private def incStep (carry b : Bool) : Bool × List Bool :=
  (carry && b, [if carry then !b else b])

private def incFinish (carry : Bool) : List Bool := if carry then [true] else []

private def inc : List Bool → List Bool := scan incStep incFinish true

private lemma inc_scan_false (bits : List Bool) : scan incStep incFinish false bits = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [scan, incStep, ih]

private lemma inc_pos (p : PosNum) : inc (encodePosNum p) = encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p => simp [inc, encodePosNum, scan, incStep, PosNum.succ, inc_scan_false]
  | bit1 p ih =>
    simpa [inc, encodePosNum, scan, incStep, PosNum.succ] using congrArg (false :: ·) ih

private lemma inc_nat (n : ℕ) : inc (encodeNat n) = encodeNat (n + 1) := by
  have h (m : Num) : inc (encodeNum m) = encodeNum m.succ := by
    cases m with
    | zero => rfl
    | pos p => exact inc_pos p
  have hs : ((n + 1 : ℕ) : Num) = (n : Num).succ := by
    apply Num.to_nat_inj.mp
    simp [Num.succ_to_nat]
  simpa only [encodeNat, hs] using h (n : Num)

private def pairStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if q = 0 then (if b then 1 else 2, [b])
  else if q = 1 then (0, [b]) else (2, [true, b])

private def pairFinish (_ : Fin 3) : List Bool := [false]

private def mapEdges := frameMap pairStep pairFinish 0

private lemma pair_scan_tail (bits : List Bool) :
    scan pairStep pairFinish 2 bits = delimit bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [scan, pairStep, delimit, ih]

private lemma pair_scan (a b : List Bool) :
    scan pairStep pairFinish 0 (delimit a ++ b) = delimit a ++ delimit b := by
  induction a with
  | nil => simp [delimit, scan, pairStep, pair_scan_tail]
  | cons x a ih => simp [delimit, scan, pairStep, ih]

private lemma mapEdges_encode (es : List (ℕ × ℕ)) :
    mapEdges (bitEncode es) = bitEncode (es.map fun e => [e.1, e.2]) := by
  change frameMap pairStep pairFinish 0 ((es.map bitEncode).map delimit).flatten = _
  rw [frameMap_frames]
  change _ = (((es.map fun e => [e.1, e.2]).map bitEncode).map delimit).flatten
  simp only [List.map_map, Function.comp_def]
  congr 2
  funext e
  change delimit (scan pairStep pairFinish 0 (delimit (bitEncode e.1) ++ bitEncode e.2)) =
    delimit (bitEncode [e.1, e.2])
  rw [pair_scan]
  congr 1
  change _ = delimit (bitEncode e.1) ++ (delimit (bitEncode e.2) ++ [])
  rw [List.append_nil]

private lemma edges_eq {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (edgesOfBits n bits).map (fun e => [e.1, e.2]) = edgeSets n bits := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have he : ∀ e ∈ (pairs n).zip bits, adjBits n bits e.1.1 e.1.2 = e.2 := by
    intro e hm
    have hp : e.1 ∈ pairs n := (List.of_mem_zip hm).1
    have hij := (mem_pairs.mp hp).1
    rw [adjBits, min_eq_left hij.le, max_eq_right hij.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) hm]
    rfl
  have hmark : markedEdges (pairs n) bits =
      (((pairs n).zip bits).filter fun e => e.2).map Prod.fst := by
    unfold markedEdges
    generalize (pairs n).zip bits = es
    induction es with
    | nil => rfl
    | cons e es ih => obtain ⟨p, b⟩ := e; cases b <;> simp [ih]
  have hf := List.filter_congr he
  have hmap : (((pairs n).zip bits).filter fun e => adjBits n bits e.1.1 e.1.2).map
      Prod.fst = (pairs n).filter (fun e => adjBits n bits e.1 e.2) := by
    have hh := List.filter_map (f := Prod.fst)
      (p := fun e : ℕ × ℕ => adjBits n bits e.1 e.2) (l := (pairs n).zip bits)
    rw [hkeys] at hh
    exact hh.symm
  rw [edgesOfBits, hmark, ← hf, hmap]
  rfl

private def nField := firstFrame
private def eField (y : List Bool) := firstFrame (afterFrame y)
private def kField (y : List Bool) := firstFrame (afterFrame (afterFrame y))

private def repack (y : List Bool) : List Bool :=
  if y.isEmpty || decide (decodeNat (nField y) < decodeNat (kField y)) then [] else
    delimit (inc (nField y)) ++
      delimit (delimit (delimit (nField y)) ++ mapEdges (eField y)) ++ inc (kField y)

private lemma repack_encode (k n m : ℕ) (es : List (ℕ × ℕ)) :
    repack (bitEncode (n, es, k, m)) =
      if k ≤ n then bitEncode ((n + 1, [n] :: es.map fun e => [e.1, e.2], k + 1) :
        HittingSet.HittingSetInstance) else [] := by
  have hn : nField (bitEncode (n, es, k, m)) = encodeNat n := by
    simp [nField, show bitEncode (n, es, k, m) = delimit (bitEncode n) ++
      bitEncode (es, k, m) from rfl]
  have he : eField (bitEncode (n, es, k, m)) = bitEncode es := by
    simp [eField, show bitEncode (n, es, k, m) = delimit (bitEncode n) ++
      (delimit (bitEncode es) ++ bitEncode (k, m)) from rfl]
  have hk : kField (bitEncode (n, es, k, m)) = encodeNat k := by
    simp [kField, show bitEncode (n, es, k, m) = delimit (bitEncode n) ++
      (delimit (bitEncode es) ++ (delimit (bitEncode k) ++ bitEncode m)) from rfl]
  have hnempty : (bitEncode (n, es, k, m)).isEmpty = false := by
    change (delimit (bitEncode n) ++ bitEncode (es, k, m)).isEmpty = false
    cases bitEncode n <;> rfl
  simp only [repack, hnempty, Bool.false_or, hn, he, hk, decode_encodeNat]
  by_cases h : k ≤ n
  · rw [ite_eq_left h, ite_eq_right (by simpa using Nat.not_lt.mpr h), inc_nat, inc_nat,
      mapEdges_encode]
    change _ = delimit (encodeNat (n + 1)) ++
      (delimit (bitEncode ([n] :: es.map fun e => [e.1, e.2])) ++ encodeNat (k + 1))
    have hcollection : bitEncode ([n] :: es.map fun e => [e.1, e.2]) =
        delimit (delimit (encodeNat n)) ++ bitEncode (es.map fun e => [e.1, e.2]) := by
      change delimit (delimit (encodeNat n) ++ []) ++ _ = _
      rw [List.append_nil]
      rfl
    rw [hcollection, List.append_assoc]
  · rw [ite_eq_right h, ite_eq_left (by simpa using Nat.lt_of_not_ge h)]

private lemma poly_repack : MetaMathlibExt.ComplexityTheory.IsPolyTime repack := by
  have hn : MetaMathlibExt.ComplexityTheory.IsPolyTime nField := polyFirstFrame
  have he : MetaMathlibExt.ComplexityTheory.IsPolyTime eField :=
    polyAfterFrame.comp polyFirstFrame
  have hk : MetaMathlibExt.ComplexityTheory.IsPolyTime kField :=
    (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hi : MetaMathlibExt.ComplexityTheory.IsPolyTime inc := polyScan _ _ _
  have hm : MetaMathlibExt.ComplexityTheory.IsPolyTime mapEdges := polyFrameMap _ _ _
  have hz : MetaMathlibExt.ComplexityTheory.IsPolyTime (fun _ : List Bool => ([] : List Bool)) := by
    have hscan : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => []) () =
        (fun _ : List Bool => []) := by
      funext x
      induction x with
      | nil => rfl
      | cons b x ih => simpa only [scan, List.nil_append] using ih
    rw [← hscan]
    exact polyScan _ _ _
  apply polyIte (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or polyIsEmpty
    (polyNatLt hn hk)) hz
  exact polyAppend (polyAppend ((hn.comp hi).comp polyDelimit)
    ((polyAppend ((hn.comp polyDelimit).comp polyDelimit) (he.comp hm)).comp polyDelimit))
    (hk.comp hi)

private def convert (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then bitEncode (target k n bits) else []

private lemma reject_empty : hittingSetSizeTwoDec [] = false := by
  rfl

private lemma decision_target {k n : ℕ} (hk : k ≤ n) (bits : List Bool) :
    hittingSetSizeTwoDec (bitEncode (target k n bits)) = true ↔
      ∃ s : Finset (Fin n), s.card = k ∧
        (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (target_wellFormed hk bits), target_feasible_iff, exact_cover_iff hk]

private lemma convert_correct (x : List Bool) :
    vertexCoverDec x = hittingSetSizeTwoDec (convert x) := by
  classical
  cases hd : decodeKG x with
  | none =>
    simp only [convert, hd]
    rw [reject_empty]
    exact kgDec_of_decodeKG_eq_none hd
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    have hx := decodeKG_eq_some_iff.mp hd
    subst x
    simp only [convert, decodeKG_encodeKG]
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · rw [ite_eq_left h]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, decision_target h.2, and_iff_right h.1]
    · rw [ite_eq_right h, reject_empty, Bool.eq_false_iff, ne_eq, vertexCoverDec,
        kgDec_encodeKG_eq_true]
      rintro ⟨hlen, s, hs, _⟩
      have hk : k ≤ n := by
        rw [← hs]
        exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      exact h ⟨hlen, hk⟩

private lemma poly_convert : MetaMathlibExt.ComplexityTheory.IsPolyTime convert := by
  have heq : convert = repack ∘ cliqueToDensest := by
    funext x
    simp only [Function.comp_apply]
    cases hd : decodeKG x with
    | none => simp [convert, cliqueToDensest, hd, repack]
    | some p =>
      obtain ⟨k, n, bits⟩ := p
      by_cases hb : bits.length = (pairs n).length
      · simp only [convert, cliqueToDensest, hd, hb, true_and, ite_true]
        rw [repack_encode, edges_eq hb]
        rfl
      · simp [convert, cliqueToDensest, hd, hb, repack]
  rw [heq]
  exact isPolyTime_cliqueToDensest.comp poly_repack

end Helpers

/-- **SAT reduces to HITTING SET with subsets of size at most 2.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP8], comment; Karp (1972),
VERTEX COVER. -/
public theorem satDec_polyManyOneRed_hittingSetSizeTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hittingSetSizeTwoDec
    := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    ((Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
      Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
      Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec)
  exact ⟨convert, poly_convert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo
