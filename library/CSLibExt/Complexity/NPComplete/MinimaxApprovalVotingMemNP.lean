/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.Fintype.Fin

/-!
# MINIMAX APPROVAL VOTING belongs to NP

Use the committee bits themselves as the witness. A ballot bounds their length, and the
ones of its bitwise XOR with the witness mark exactly the disagreements. With no ballots,
the binary candidate count could be exponentially large, so compare the two binary sizes
instead and use an empty witness.

Source: derived here for the decision problem in `MinimaxApprovalVotingDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyFilter : IsPolyTime (List.filter (id : Bool → Bool)) := by
  have h : List.filter (id : Bool → Bool) =
      scan (fun _ b => ((), if b then [true] else [])) (fun _ => []) () := by
    funext l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, ih]
  rw [h]
  exact polyScan _ _ _

-- The context consists of the framed distance bound followed by the committee.
private def closeEnough (ctx r : List Bool) : Bool :=
  let diff := List.zipWith xor (afterFrame ctx) (unframeBits r)
  !frameLt (firstFrame ctx) (bitEncode (diff.filter id))

private def verify (q : List Bool × List Bool) : Bool :=
  let m := firstFrame q.1
  let rows := firstFrame (afterFrame q.1)
  let kd := afterFrame (afterFrame q.1)
  let k := firstFrame kd
  let d := afterFrame kd
  let w := q.2
  (bitDecode (α := MinimaxApprovalVotingInstance) q.1).isSome &&
    if frameLt [] rows then
      frameCountEq m (bitEncode w) && frameCountEq k (bitEncode (w.filter id)) &&
      allF frameCountEq m rows && allF closeEnough (delimit d ++ w) rows
    else !decide (decodeNat m < decodeNat k)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have diff := (polyPair (f.comp a) (a.comp u)).comp ZipXor.isPolyTime_zipWith_xor
  have near : IsPolyTime fun s => closeEnough (firstFrame s) (afterFrame s) :=
    polyNotB (polyFrameLt (f.comp f) ((diff.comp polyFilter).comp polyEncode))
  have inst : PolyDecodable MinimaxApprovalVotingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have x := f.comp u
  have w := a.comp u
  have m := x.comp f
  have rows := (x.comp a).comp f
  have kd := (x.comp a).comp a
  have committee := combine Bool.and (polyFrameCountEq m (w.comp polyEncode))
    (polyFrameCountEq (kd.comp f) ((w.comp polyFilter).comp polyEncode))
  have widths := polyAllF (P := frameCountEq) (polyFrameCountEq f a) m rows
  have distances := polyAllF (P := closeEnough) near (polyPack (kd.comp a) w) rows
  have check := polyIteB (polyFrameLt (polyConst []) rows)
    (combine Bool.and (combine Bool.and committee widths) distances)
    (polyNotB (polyNatLt m (kd.comp f)))
  refine polyFromRaw (combine Bool.and (inst _ x) check) fun ⟨p, t⟩ => ?_
  have pair : bitEncode (p, t) = delimit (bitEncode p) ++ bitEncode t := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem ballot_payload {r v : List Bool} (hr : bitDecode r = some v) :
    unframeBits r = v := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some v at hr
  obtain ⟨ps, hp, hv⟩ := Option.bind_eq_some_iff.mp hr
  have he : ps = v.map bitEncode := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hv).imp fun _ _ h => bool_eq_of_decode h
  rw [blocks_decode_sound hp, he]
  exact unframeBits_encode v

private theorem verify_iff {x : List Bool} {m k d : ℕ} {vs : List (List Bool)}
    (hx : bitDecode x = some (m, vs, k, d)) (w : List Bool) :
    verify (x, w) = true ↔
      if 0 < vs.length then
        w.length = m ∧ (w.filter id).length = k ∧ WellFormed (m, vs, k, d) ∧
          ∀ v ∈ vs, ((List.zipWith xor w v).filter id).length ≤ d
      else k ≤ m := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hx
  obtain ⟨hv, hkd⟩ := decode_pair_fields ht
  obtain ⟨hk, hd⟩ := decode_pair_fields hkd
  have widths := allF_decode (P := frameCountEq) (c := firstFrame x)
    (Q := fun v => decide (v.length = m)) hv fun _ _ hr => by
      rw [frameCountEq_decode hr, Option.some.inj hm]
  have distances := allF_decode (P := closeEnough)
    (c := delimit (afterFrame (afterFrame (afterFrame x))) ++ w)
    (Q := fun v => !decide (d < ((List.zipWith xor w v).filter id).length)) hv fun _ _ hr => by
      simp only [closeEnough, firstFrame_delimit, afterFrame_delimit, ballot_payload hr,
        frameLt_decode (bitDecode_bitEncode _), Option.some.inj hd]
  simp only [verify, hx, Option.isSome_some, Bool.true_and, frameLt_decode hv,
    show decodeNat [] = 0 from rfl, decide_eq_true_eq, widths, distances,
    frameCountEq_decode (bitDecode_bitEncode _), Option.some.inj hm, Option.some.inj hk]
  split <;> simp [WellFormed, and_assoc]

private theorem distance {m : ℕ} (s : Fin m → Bool) {v : List Bool} (hv : v.length = m) :
    ((List.zipWith xor (List.ofFn s) v).filter id).length =
      hammingDist s (fun j : Fin m => v.getD j false) := by
  have hz : List.zipWith xor (List.ofFn s) v =
      List.ofFn (fun j => xor (s j) (v.getD j false)) := by
    apply List.ext_getElem
    · simp [hv]
    · intro i hi _
      have hi' : i < v.length := by simpa [hv] using hi
      simp [List.getD, List.getElem?_eq_getElem hi']
  rw [hz, ← List.countP_eq_length_filter, List.countP_ofFn, hammingDist]
  congr 1

private theorem no_votes (m k d : ℕ) :
    WellFormed (m, [], k, d) ∧ MinimaxApprovalVotingFeasible (m, [], k, d) ↔ k ≤ m := by
  simp only [WellFormed, MinimaxApprovalVotingFeasible, List.not_mem_nil, false_implies,
    forall_const, true_and, and_true]
  constructor
  · rintro ⟨s, hs⟩
    exact le_trans (le_of_eq hs.symm) ((Finset.card_filter_le _ _).trans (by simp))
  · intro hk
    obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
      (n := k) (by simpa using hk)
    exact ⟨fun j => decide (j ∈ t), by simpa using ht⟩

/-- **MINIMAX APPROVAL VOTING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimaxApprovalVoting_mem_NP :
    minimaxApprovalVotingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  rw [Polynomial.eval_X]
  cases hx : bitDecode (α := MinimaxApprovalVotingInstance) x with
  | none => simp [minimaxApprovalVotingDec, hx, verify]
  | some i =>
    obtain ⟨m, vs, k, d⟩ := i
    simp only [minimaxApprovalVotingDec, hx, decide_eq_true_eq, verify_iff hx]
    cases vs with
    | nil =>
      rw [no_votes]
      simp only [List.length_nil, lt_self_iff_false, ite_false]
      exact ⟨fun h => ⟨[], Nat.zero_le _, h⟩, fun ⟨_, _, h⟩ => h⟩
    | cons v vs =>
      simp only [List.length_cons, Nat.succ_pos, ite_true]
      constructor
      · rintro ⟨hw, s, hs, hdist⟩
        refine ⟨List.ofFn s, ?_, List.length_ofFn, ?_, hw, fun r hr => ?_⟩
        · have hrows := (decode_pair_fields (decode_pair_fields hx).2).1
          have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hrows
          have := length_frames (afterFrame x)
          have := length_afterFrame_le x
          have hv : v.length = m := hw v List.mem_cons_self
          simp only [List.length_ofFn, List.map_cons, List.sum_cons] at h ⊢
          omega
        · rw [← List.countP_eq_length_filter, List.countP_ofFn]
          exact hs
        · rw [distance s (hw r hr)]
          exact hdist r hr
      · rintro ⟨w, _, rfl, hk, hw, hdist⟩
        refine ⟨hw, w.get, ?_, fun r hr => ?_⟩
        · rw [← List.countP_eq_length_filter] at hk
          exact (List.countP_ofFn w.get id).symm.trans (by rw [List.ofFn_get]; exact hk)
        · rw [← distance w.get (hw r hr), List.ofFn_get]
          exact hdist r hr

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
