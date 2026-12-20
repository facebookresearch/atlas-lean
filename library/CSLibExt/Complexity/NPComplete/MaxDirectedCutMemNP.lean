/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxDirectedCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Flatten

/-!
# MAX DIRECTED CUT belongs to NP

A certificate lists exactly `K` distinct input arcs. They can all leave the same side of a cut
if and only if no tail in the list is a head in the list: take the tails as the first side.
The verifier checks these conditions on binary payloads without enumerating `Fin n`. For a
successful cut, copying just the frames of `K` crossing arcs in input order gives a certificate
no longer than the input, even when the binary encodings are not canonical.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open FrameCount (countCheck isPolyTime_countCheck)

/-! ### Counting selected arcs -/

private def crossing (S : Finset ℕ) (a : ℕ × ℕ) : Bool := decide (a.1 ∈ S ∧ a.2 ∉ S)

/-- Count a cut by filtering the input list. The endpoint bounds give surjectivity from
pairs of vertices, and distinctness ensures that counting list entries counts arcs. -/
private theorem cutSize_eq {i : MaxDirectedCutInstance} (hw : WellFormed i)
    (V : Finset (Fin i.1)) (S : Finset ℕ) (hs : ∀ v : Fin i.1, v ∈ V ↔ v.val ∈ S) :
    cutSize i V = (i.2.1.filter (crossing S)).length := by
  classical
  rw [cutSize, ← List.toFinset_card_of_nodup (hw.1.1.filter (crossing S))]
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, he, hu, hv⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨he, decide_eq_true ⟨(hs _).mp hu, mt (hs _).mpr hv⟩⟩)
  · intro p _ q _ h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    have ha := hw.1.2 (a, b) he
    have hc' : a ∈ S ∧ b ∉ S := of_decide_eq_true hc
    refine ⟨(⟨a, ha.1⟩, ⟨b, ha.2.1⟩), Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ _, he, (hs _).mpr hc'.1, mt (hs _).mp hc'.2⟩

private def separated (F : List (ℕ × ℕ)) : Prop := ∀ a ∈ F, ∀ b ∈ F, a.1 ≠ b.2

private theorem feasible_of_selection {i : MaxDirectedCutInstance} (hw : WellFormed i)
    {F : List (ℕ × ℕ)} (hnd : F.Nodup) (hsub : F ⊆ i.2.1) (hlen : F.length = i.2.2)
    (hsep : separated F) : MaxDirectedCutFeasible i := by
  let S := (F.map Prod.fst).toFinset
  refine ⟨Finset.univ.filter (fun v : Fin i.1 => v.val ∈ S), ?_⟩
  rw [cutSize_eq hw _ S (by simp), ← hlen]
  apply List.Subperm.length_le (hnd.subperm ?_)
  intro a ha
  refine List.mem_filter.mpr ⟨hsub ha, decide_eq_true ⟨?_, ?_⟩⟩
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  · intro h
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact hsep b hb a ha heq

private theorem selection_of_feasible {i : MaxDirectedCutInstance} (hw : WellFormed i)
    (hf : MaxDirectedCutFeasible i) :
    ∃ F : List (ℕ × ℕ), F.Sublist i.2.1 ∧ F.length = i.2.2 ∧ separated F := by
  obtain ⟨V, hV⟩ := hf
  let S := V.image Fin.val
  have hs : ∀ v : Fin i.1, v ∈ V ↔ v.val ∈ S := by simp [S, Fin.val_inj]
  rw [cutSize_eq hw V S hs] at hV
  let L := i.2.1.filter (crossing S)
  refine ⟨L.take i.2.2, (List.take_sublist _ L).trans List.filter_sublist,
    List.length_take_of_le hV, ?_⟩
  have h (a : ℕ × ℕ) (ha : a ∈ L.take i.2.2) : a.1 ∈ S ∧ a.2 ∉ S :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take ha)).2
  intro a ha b hb heq
  exact (h b hb).2 (heq ▸ (h a ha).1)

/-! ### Selecting raw frames -/

/-- Deleting elements from a decoded list can be witnessed by deleting entire frames,
without re-encoding their payloads. -/
private theorem decode_sublist {α : Type} [BitstringEncoding α] {x : List Bool} {E F : List α}
    (hx : bitDecode x = some E) (hsub : F.Sublist E) :
    ∃ w : List Bool, w.length ≤ x.length ∧ bitDecode w = some F := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some E at hx
  obtain ⟨ps, hp, hmap⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hp]
  clear hp hx
  have hps := List.mapM_eq_some_iff_forall₂.mp hmap
  clear hmap
  suffices ∃ qs, List.Sublist qs ps ∧ List.Forall₂ (fun p a => bitDecode p = some a) qs F by
    obtain ⟨qs, hq, hdec⟩ := this
    refine ⟨(qs.map delimit).flatten, (hq.map delimit).flatten.length_le, ?_⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some F
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hdec
  induction hps generalizing F with
  | nil =>
    obtain rfl := List.sublist_nil.mp hsub
    exact ⟨[], .slnil, .nil⟩
  | cons hp _ ih =>
    rcases List.sublist_cons_iff.mp hsub with h | ⟨l, rfl, h⟩
    · obtain ⟨qs, hq, hd⟩ := ih h
      exact ⟨qs, hq.cons _, hd⟩
    · obtain ⟨qs, hq, hd⟩ := ih h
      exact ⟨_ :: qs, hq.cons_cons _, .cons hp hd⟩

/-! ### Testing distinctness without assuming canonical binary encodings -/

private def endpoints (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem endpoints_eq {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    endpoints p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private def sameArc (p q : List Bool) : Bool := decide (endpoints p = endpoints q)

private def uniqueFrames (x : List Bool) : Bool := countCheck false x [true, true]

private theorem uniqueFrames_iff {x : List Bool} {ps : List (List Bool)}
    (hx : undelimitBlocks x = some ps) : uniqueFrames x = true ↔ ps.Nodup := by
  simp only [uniqueFrames, countCheck, hx, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, not_le, List.length_cons, List.length_nil,
    Nat.lt_succ_iff, List.nodup_iff_count_le_one]
  refine ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p ∈ ps
  · exact h p hp
  · simp [List.count_eq_zero_of_not_mem hp]

-- Use the same multiplicity test on just two payloads to distinguish their raw spellings.
private def noAlias (p q : List Bool) : Bool :=
  !(sameArc p q && uniqueFrames (delimit p ++ delimit q))

private theorem noAlias_iff (p q : List Bool) :
    noAlias p q = true ↔ (endpoints p = endpoints q → p = q) := by
  have h : undelimitBlocks (delimit p ++ delimit q) = some [p, q] := by
    simpa using undelimitBlocks_flatten_delimit [p, q]
  rw [noAlias, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, uniqueFrames_iff h]
  simp [sameArc]

private def distinctEndpoints (x : List Bool) : Bool :=
  uniqueFrames x && allF (fun l p => allF noAlias p l) x x

/-- A list of ordered pairs has no repetitions precisely when its raw payloads are distinct
and projection to the two decoded endpoints is injective on those payloads. -/
private theorem distinctEndpoints_iff {x : List Bool} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some E) : distinctEndpoints x = true ↔ E.Nodup := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some E at hx
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he : ps.map endpoints = E := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ h => endpoints_eq h
  rw [distinctEndpoints, Bool.and_eq_true, uniqueFrames_iff hp, ← he]
  simp only [allF, hp, List.all_eq_true, noAlias_iff]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi, fun hd => ⟨hd.of_map _, List.inj_on_of_nodup_map hd⟩⟩

private theorem polyUniqueFrames {X : List Bool → List Bool} (hx : IsPolyTime X) :
    IsPolyTime fun s => uniqueFrames (X s) :=
  (StreamScan.polyPair hx (polyConst [true, true])).comp (isPolyTime_countCheck false)

private theorem polySameArc : IsPolyTime fun s => sameArc (firstFrame s) (afterFrame s) := by
  simp only [sameArc, endpoints, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyDistinctEndpoints {X : List Bool → List Bool} (hx : IsPolyTime X) :
    IsPolyTime fun s => distinctEndpoints (X s) := by
  have htwo := polyPack polyFirstFrame (polyAfterFrame.comp StreamScan.polyDelimit)
  have ha : IsPolyTime fun s => noAlias (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and polySameArc (polyUniqueFrames htwo))
  exact combine Bool.and (polyUniqueFrames hx) (polyAllF (P := fun l p => allF noAlias p l)
    (polyAllF ha polyAfterFrame polyFirstFrame) hx hx)

/-! ### Polynomial-time verification on raw inputs -/

private def validArc (n p : List Bool) : Bool :=
  decide ((endpoints p).1 < decodeNat n ∧ (endpoints p).2 < decodeNat n ∧
    (endpoints p).1 ≠ (endpoints p).2)

private def checkArcSubset (n e f : List Bool) : Bool :=
  distinctEndpoints e && allF validArc n e && distinctEndpoints f &&
    allF (fun l p => anyF sameArc p l) e f

private theorem checkArcSubset_iff {n e f : List Bool} {N : ℕ} {E F : List (ℕ × ℕ)}
    (hn : bitDecode n = some N) (he : bitDecode e = some E) (hf : bitDecode f = some F) :
    checkArcSubset n e f = true ↔
      (E.Nodup ∧ ∀ a ∈ E, a.1 < N ∧ a.2 < N ∧ a.1 ≠ a.2) ∧ F.Nodup ∧ F ⊆ E := by
  have hvalid := allF_decode (P := validArc) (c := n)
    (Q := fun a => decide (a.1 < N ∧ a.2 < N ∧ a.1 ≠ a.2)) he fun _ _ h => by
      rw [validArc, endpoints_eq h, Option.some.inj hn]
  have hsub := allF_decode (P := fun l p => anyF sameArc p l) (c := e)
    (Q := fun a => E.any fun b => decide (a = b)) hf fun p a h => by
      rw [anyF_decode he]
      intro q b hq
      rw [sameArc, endpoints_eq h, endpoints_eq hq]
  simp only [checkArcSubset, hvalid, hsub, Bool.and_eq_true, distinctEndpoints_iff he,
    distinctEndpoints_iff hf, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, and_assoc]
  simp [List.subset_def]

private theorem polyCheckArcSubset {N E F : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hf : IsPolyTime F) :
    IsPolyTime fun s => checkArcSubset (N s) (E s) (F s) := by
  have hv : IsPolyTime fun s => validArc (firstFrame s) (afterFrame s) := by
    have hu := polyAfterFrame.comp polyFirstFrame
    have hw := polyAfterFrame.comp polyAfterFrame
    simp only [validArc, endpoints, ne_eq]
    exact combine Bool.and (polyNatLt hu polyFirstFrame)
      (combine Bool.and (polyNatLt hw polyFirstFrame) (polyNotB (polyNatEq hu hw)))
  have hm := polyAllF (P := fun l p => anyF sameArc p l)
    (polyAnyF polySameArc polyAfterFrame polyFirstFrame) he hf
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyDistinctEndpoints he)
    (polyAllF hv hn he)) (polyDistinctEndpoints hf)) hm

private def different (a b : List Bool) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (afterFrame b))

private def separateFrom (w a : List Bool) : Bool := allF different a w

private theorem separated_iff {w : List Bool} {F : List (ℕ × ℕ)} (hw : bitDecode w = some F) :
    allF separateFrom w w = true ↔ separated F := by
  rw [allF_decode hw (Q := fun a => F.all fun b => !decide (a.1 = b.2))]
  · simp [separated]
  · intro a u hu
    rw [separateFrom, allF_decode hw]
    intro b v hv
    rw [different, Option.some.inj (decode_pair_fields hu).1,
      Option.some.inj (decode_pair_fields hv).2]

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxDirectedCutInstance) q.1).isSome &&
    (bitDecode (α := List (ℕ × ℕ)) q.2).isSome &&
    checkArcSubset (firstFrame q.1) (firstFrame (afterFrame q.1)) q.2 &&
    decide (0 < decodeNat (afterFrame (afterFrame q.1))) &&
    frameCountEq (afterFrame (afterFrame q.1)) q.2 && allF separateFrom q.2 q.2

private theorem verify_iff {x w : List Bool} {i : MaxDirectedCutInstance} {F : List (ℕ × ℕ)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some F) :
    verify (x, w) = true ↔ WellFormed i ∧ F.Nodup ∧ F ⊆ i.2.1 ∧ F.length = i.2.2 ∧ separated F := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    checkArcSubset_iff hn he hw, frameCountEq_decode hw, Option.some.inj hk,
    decide_eq_true_eq, separated_iff hw, WellFormed]
  tauto

private theorem polyVerify : IsPolyTime verify := by
  have hA := polyAfterFrame
  have hF := polyFirstFrame
  have hdiff : IsPolyTime fun s => different (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq (hF.comp hF) (hA.comp hA))
  have hsep : IsPolyTime fun s => separateFrom (firstFrame s) (afterFrame s) :=
    polyAllF hdiff hA hF
  have hunframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hF.comp hunframe
  have hw := hA.comp hunframe
  have hk := (hx.comp hA).comp hA
  have hlist := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hlist polyDecodable_nat)
  have hfields := combine Bool.and (hi _ hx) (hlist _ hw)
  have harcs := polyCheckArcSubset (hx.comp hF) ((hx.comp hA).comp hF) hw
  have hpos := polyNatLt (polyConst []) hk
  have h := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hfields harcs) hpos) (polyFrameCountEq hk hw)) (polyAllF hsep hw hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  rfl

/-- **MAX DIRECTED CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maxDirectedCut_mem_NP :
    maxDirectedCutDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxDirectedCutInstance) x with
  | none => simp [maxDirectedCutDec, hx, verify]
  | some i =>
    simp only [maxDirectedCutDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, hsub, hlen, hsep⟩ := selection_of_feasible hw hf
      obtain ⟨n, r, hx', _, hr⟩ := decoded_pair_parts hx
      obtain ⟨e, k, hr', he, _⟩ := decoded_pair_parts hr
      obtain ⟨w, hle, hdec⟩ := decode_sublist he hsub
      refine ⟨w, hle.trans ?_, (verify_iff hx hdec).mpr
        ⟨hw, hw.1.1.sublist hsub, hsub.subset, hlen, hsep⟩⟩
      rw [hx', hr']
      simp only [List.length_append, length_delimit]
      omega
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none => simp [verify, hw] at hv
      | some F =>
        obtain ⟨hi, hnd, hsub, hlen, hsep⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, feasible_of_selection hi hnd hsub hlen hsep⟩

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
