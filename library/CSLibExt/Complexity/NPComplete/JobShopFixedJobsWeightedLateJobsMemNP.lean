/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsBounds
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain

/-!
# NP membership for job shops with a fixed number of jobs and a late-weight budget

The certificate supplies a list of operation indices and a table of times. Starting
at zero, the list must contain the successor of each index whenever the successor
exists in a job. Thus loops over that list cover every operation, even if indices
are repeated or out of order. The table is only a source of proposed start times:
the verifier computes finishes itself and needs no promises about the table shape.
The loops over jobs and the sum of the late weights have fixed size.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness
open JobShopScheduling (Task taskLength taskProcessor)
open MultipurposeFlowShopPrecedenceMakespan (Prec PrecedenceWellFormed)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Input := JobShopFixedJobsWeightedTardinessInstance

-- The verifier reads a framed instance followed by the certificate.
private def shop (q : Bits) := firstFrame (firstFrame q)
private def jobs (q : Bits) := firstFrame (afterFrame (shop q))
private def triples (q : Bits) := firstFrame (afterFrame (firstFrame q))
private def edges (q : Bits) := afterFrame (afterFrame (firstFrame q))
private def indices (q : Bits) := firstFrame (afterFrame q)
private def row (q : Bits) (j : ℕ) := frameAt (encodeNat j) (jobs q)
private def dates (q : Bits) (j : ℕ) := frameAt (encodeNat j) (triples q)
private def op (q : Bits) (j l : ℕ) := frameAt (encodeNat l) (row q j)
private def machine (q : Bits) (j l : ℕ) := afterFrame (op q j l)
private def start (q : Bits) (j l : ℕ) :=
  firstFrame (frameAt (encodeNat l) (frameAt (encodeNat j) (afterFrame (afterFrame q))))
private def finish (q : Bits) (j l : ℕ) :=
  encodeNat (decodeNat (start q j l) + decodeNat (firstFrame (op q j l)))
private def lastAt (q : Bits) (j l : ℕ) := frameCountEq (encodeNat (l + 1)) (row q j)
private def listed (q : Bits) (l : ℕ) :=
  ClosureCertificatesRaw.natMemRaw (indices q) (encodeNat l)
private def edge (q : Bits) (a b : ℕ) :=
  anyF (fun _ p => decide (decodeNat (firstFrame p) = a) &&
    decide (decodeNat (afterFrame p) = b)) [] (edges q)

private def localTest (j : ℕ) (q : Bits) (l : ℕ) : Bool :=
  !frameLt (encodeNat l) (row q j) ||
    (decide (0 < decodeNat (machine q j l)) &&
      !decide (decodeNat (firstFrame (shop q)) < decodeNat (machine q j l)) &&
      (!frameLt (encodeNat (l + 1)) (row q j) ||
        (listed q (l + 1) &&
          !decide (decodeNat (machine q j l) = decodeNat (machine q j (l + 1))) &&
          !decide (decodeNat (start q j (l + 1)) < decodeNat (finish q j l)))))

private def pairTest (a b : ℕ) (q : Bits) (l r : ℕ) : Bool :=
  !frameLt (encodeNat l) (row q a) || !frameLt (encodeNat r) (row q b) ||
    ((!decide (decodeNat (machine q a l) = decodeNat (machine q b r)) ||
      ((!decide (decodeNat (start q a l) = decodeNat (start q b r)) ||
        (decide (a = b) && decide (l = r))) &&
       (!decide (decodeNat (start q a l) < decodeNat (start q b r)) ||
        !decide (decodeNat (start q b r) < decodeNat (finish q a l))))) &&
      (!(edge q a b && lastAt q a l) ||
        !decide (decodeNat (start q b r) < decodeNat (finish q a l))))

private def charge (q : Bits) (j : ℕ) : ℕ :=
  if anyF (fun c p => lastAt c j (decodeNat p) &&
      decide (decodeNat (firstFrame (afterFrame (dates c j))) <
        decodeNat (finish c j (decodeNat p)))) q (indices q) then
    decodeNat (afterFrame (afterFrame (dates q j))) else 0

private def oneJob (q : Bits) (j : ℕ) : Bool :=
  frameLt (encodeNat 0) (row q j) &&
    !decide (decodeNat (start q j 0) < decodeNat (firstFrame (dates q j))) &&
    allF (fun c p => localTest j c (decodeNat p)) q (indices q)

private def twoJobs (q : Bits) (a b : ℕ) : Bool :=
  allF (fun c p => allF (fun d s =>
    pairTest a b (firstFrame d) (decodeNat (afterFrame d)) (decodeNat s))
    (delimit c ++ p) (indices c)) q (indices q)

private def allJobs (k : ℕ) (f : Fin k → Bool) := decide (∀ j, f j = true)

private def inspectShop (k : ℕ) (q : Bits) : Bool :=
  frameCountEq (encodeNat k) (jobs q) && frameCountEq (encodeNat k) (triples q) &&
  decide (0 < decodeNat (firstFrame (shop q))) && listed q 0 &&
  allF (fun _ p => decide (decodeNat (firstFrame p) < k) &&
    decide (decodeNat (afterFrame p) < k)) [] (edges q) &&
  allJobs k (fun a => !edge q a a && oneJob q a &&
    allJobs k (fun b => twoJobs q a b &&
      allJobs k (fun c => !(edge q a b && edge q b c) || edge q a c))) &&
  !decide (decodeNat (afterFrame (afterFrame (shop q))) < ∑ j : Fin k, charge q j)

/-! ### Polynomial time on all strings -/

section

variable {q p r : Bits → Bits}

private theorem polyRow (h : IsPolyTime q) (j : ℕ) : IsPolyTime fun s => row (q s) j :=
  polyFrameAt (polyConst _) ((((h.comp polyFirstFrame).comp polyFirstFrame).comp
    polyAfterFrame).comp polyFirstFrame)

private theorem polyDates (h : IsPolyTime q) (j : ℕ) : IsPolyTime fun s => dates (q s) j :=
  polyFrameAt (polyConst _) (((h.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame)

private theorem polyPositions (h : IsPolyTime q) : IsPolyTime fun s => indices (q s) :=
  (h.comp polyAfterFrame).comp polyFirstFrame

private theorem polyEdge (h : IsPolyTime q) (a b : ℕ) : IsPolyTime fun s => edge (q s) a b := by
  unfold edge
  refine polyAnyF ?_ (polyConst _) (((h.comp polyFirstFrame).comp polyAfterFrame).comp
    polyAfterFrame)
  simpa only [Function.comp_apply, decode_encodeNat] using combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyConst (encodeNat a)))
    (polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyConst (encodeNat b)))

-- An operation and its successor can both be looked up using a position from
-- the certificate, regardless of how that position was encoded.
private theorem polyCursor (hp : IsPolyTime p) :
    (IsPolyTime fun s => encodeNat (decodeNat (p s))) ∧
    (IsPolyTime fun s => encodeNat (decodeNat (p s) + 1)) := by
  constructor
  · simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      using hp.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  · simpa only [decode_encodeNat] using polyEncodeAdd hp (polyConst (encodeNat 1))

private theorem polyLocal (j : ℕ) :
    IsPolyTime fun s => localTest j (firstFrame s) (decodeNat (afterFrame s)) := by
  have h := polyRow polyFirstFrame j
  obtain ⟨hl, hn⟩ := polyCursor polyAfterFrame
  have ht := polyFrameAt (polyConst (encodeNat j))
    ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
  have hm := (polyFrameAt hl h).comp polyAfterFrame
  have he := polyEncodeAdd ((polyFrameAt hl ht).comp polyFirstFrame)
    ((polyFrameAt hl h).comp polyFirstFrame)
  exact combine Bool.or (polyNotB (polyFrameLt hl h)) (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) hm)
      (polyNotB (polyNatLt (((polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame).comp
        polyFirstFrame) hm)))
    (combine Bool.or (polyNotB (polyFrameLt hn h)) (combine Bool.and
      (combine Bool.and (ClosureCertificatesRaw.polyNatMemRaw (polyPositions polyFirstFrame) hn)
        (polyNotB (polyNatEq hm ((polyFrameAt hn h).comp polyAfterFrame))))
      (polyNotB (polyNatLt ((polyFrameAt hn ht).comp polyFirstFrame) he)))))

private theorem polyPairTest (a b : ℕ) (h : IsPolyTime q) (hp : IsPolyTime p) (hr : IsPolyTime r) :
    IsPolyTime fun s => pairTest a b (q s) (decodeNat (p s)) (decodeNat (r s)) := by
  obtain ⟨hl, hn⟩ := polyCursor hp
  have ht := (polyCursor hr).1
  have ha := polyRow h a
  have hb := polyRow h b
  have hx := polyFrameAt hl ha
  have hy := polyFrameAt ht hb
  have table := (h.comp polyAfterFrame).comp polyAfterFrame
  have hs := (polyFrameAt hl (polyFrameAt (polyConst (encodeNat a)) table)).comp polyFirstFrame
  have hu := (polyFrameAt ht (polyFrameAt (polyConst (encodeNat b)) table)).comp polyFirstFrame
  have he := polyEncodeAdd hs (hx.comp polyFirstFrame)
  have hsame : IsPolyTime fun _ : Bits => decide (a = b) := polyHead (polyConst [decide (a = b)])
  have sameMachine := polyNatEq (hx.comp polyAfterFrame) (hy.comp polyAfterFrame)
  have unique := combine Bool.or (polyNotB (polyNatEq hs hu))
    (combine Bool.and hsame (polyNatEq hp hr))
  have wait := combine Bool.or (polyNotB (polyNatLt hs hu)) (polyNotB (polyNatLt hu he))
  have ordered := combine Bool.and (polyEdge h a b) (polyFrameCountEq hn ha)
  exact combine Bool.or (combine Bool.or (polyNotB (polyFrameLt hl ha))
    (polyNotB (polyFrameLt ht hb))) (combine Bool.and
      (combine Bool.or (polyNotB sameMachine) (combine Bool.and unique wait))
      (combine Bool.or (polyNotB ordered) (polyNotB (polyNatLt hu he))))

private theorem polyJobs {k : ℕ} {f : Bits → Fin k → Bool}
    (hf : ∀ j, IsPolyTime fun s => f s j) : IsPolyTime fun s => allJobs k (f s) := by
  suffices ∀ J : Finset (Fin k), IsPolyTime fun s => decide (∀ j ∈ J, f s j = true) by
    simpa [allJobs] using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty =>
    have h : IsPolyTime (fun _ : Bits => true) := polyHead (polyConst [true])
    simpa using h
  | @insert j J _ ih =>
    convert combine Bool.and (hf j) ih using 1
    funext s
    rw [Bool.eq_iff_iff]
    simp

private theorem polyCharge (h : IsPolyTime q) (j : ℕ) :
    IsPolyTime fun s => encodeNat (charge (q s) j) := by
  obtain ⟨hl, hn⟩ := polyCursor polyAfterFrame
  have hd := ((polyDates polyFirstFrame j).comp polyAfterFrame).comp polyFirstFrame
  have ht := polyFrameAt (polyConst (encodeNat j))
    ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame)
  have he := polyEncodeAdd ((polyFrameAt hl ht).comp polyFirstFrame)
    ((polyFrameAt hl (polyRow polyFirstFrame j)).comp polyFirstFrame)
  have late := polyAnyF (P := fun c p => lastAt c j (decodeNat p) &&
      decide (decodeNat (firstFrame (afterFrame (dates c j))) <
        decodeNat (finish c j (decodeNat p))))
    (combine Bool.and (polyFrameCountEq hn (polyRow polyFirstFrame j)) (polyNatLt hd he))
    h (polyPositions h)
  have hw := (((polyDates h j).comp polyAfterFrame).comp polyAfterFrame).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  simpa only [charge, apply_ite encodeNat, Function.comp_apply,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
    polyIte late hw (polyConst (encodeNat 0))

private theorem polyTotal (h : IsPolyTime q) {k : ℕ} (J : Finset (Fin k)) :
    IsPolyTime fun s => encodeNat (∑ j ∈ J, charge (q s) j) := by
  induction J using Finset.induction_on with
  | empty => simpa using polyConst (encodeNat 0)
  | @insert j J hj ih =>
    simpa only [Finset.sum_insert hj, decode_encodeNat] using polyEncodeAdd (polyCharge h j) ih

private theorem polyInspect (h : IsPolyTime q) (k : ℕ) :
    IsPolyTime fun s => inspectShop k (q s) := by
  have hi := h.comp polyFirstFrame
  have hs := hi.comp polyFirstFrame
  have he : IsPolyTime fun s => allF (fun _ p => decide (decodeNat (firstFrame p) < k) &&
      decide (decodeNat (afterFrame p) < k)) [] (edges (q s)) := by
    refine polyAllF ?_ (polyConst _) ((hi.comp polyAfterFrame).comp polyAfterFrame)
    simpa only [Function.comp_apply, decode_encodeNat] using combine Bool.and
      (polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyConst (encodeNat k)))
      (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyConst (encodeNat k)))
  have h1 (a : ℕ) : IsPolyTime fun s => oneJob (q s) a := by
    have ht := polyFrameAt (polyConst (encodeNat a)) ((h.comp polyAfterFrame).comp polyAfterFrame)
    unfold oneJob
    exact combine Bool.and (combine Bool.and (polyFrameLt (polyConst _) (polyRow h a))
      (polyNotB (polyNatLt ((polyFrameAt (polyConst _) ht).comp polyFirstFrame)
        ((polyDates h a).comp polyFirstFrame)))) (polyAllF (polyLocal a) h (polyPositions h))
  have h2 (a b : ℕ) : IsPolyTime fun s => twoJobs (q s) a b := by
    unfold twoJobs
    refine polyAllF ?_ h (polyPositions h)
    exact polyAllF (polyPairTest a b (polyFirstFrame.comp polyFirstFrame)
      (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
      (polyPack polyFirstFrame polyAfterFrame) (polyPositions polyFirstFrame)
  have hc : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame (shop (q s)))) <
      ∑ j : Fin k, charge (q s) j) := by
    have hb := polyNatLt ((hs.comp polyAfterFrame).comp polyAfterFrame)
      (polyTotal h (Finset.univ : Finset (Fin k)))
    simp only [decode_encodeNat] at hb
    exact hb
  unfold inspectShop
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
      (polyFrameCountEq (polyConst _) ((hs.comp polyAfterFrame).comp polyFirstFrame))
      (polyFrameCountEq (polyConst _) ((hi.comp polyAfterFrame).comp polyFirstFrame)))
      (polyNatLt (polyConst []) (hs.comp polyFirstFrame)))
    (ClosureCertificatesRaw.polyNatMemRaw (polyPositions h) (polyConst _))) he) ?_) (polyNotB hc)
  refine polyJobs fun a => combine Bool.and
    (combine Bool.and (polyNotB (polyEdge h a a)) (h1 a)) (polyJobs fun b =>
      combine Bool.and (h2 a b) (polyJobs fun c => ?_))
  exact combine Bool.or (polyNotB (combine Bool.and (polyEdge h a b) (polyEdge h b c)))
    (polyEdge h a c)

end

/-! ### Reading the checked positions -/

variable {q : Bits} {i : Input} {L : List ℕ}

private structure Parsed (q : Bits) (i : Input) (L : List ℕ) : Prop where
  rows : bitDecode (jobs q) = some i.1.2.1
  data : bitDecode (triples q) = some i.2.1
  pairs : bitDecode (edges q) = some i.2.2
  ids : bitDecode (indices q) = some L
  machines : decodeNat (firstFrame (shop q)) = i.1.1
  budget : decodeNat (afterFrame (afterFrame (shop q))) = i.1.2.2

private theorem parse (hx : bitDecode (firstFrame q) = some i)
    (hl : bitDecode (indices q) = some L) : Parsed q i L := by
  obtain ⟨hs, hr⟩ := decode_pair_fields (a := i.1) (b := i.2) hx
  obtain ⟨hm, ht⟩ := decode_pair_fields (a := i.1.1) (b := i.1.2) hs
  obtain ⟨hj, hk⟩ := decode_pair_fields (a := i.1.2.1) (b := i.1.2.2) ht
  obtain ⟨hd, he⟩ := decode_pair_fields (a := i.2.1) (b := i.2.2) hr
  exact ⟨hj, hd, he, hl, Option.some.inj hm, Option.some.inj hk⟩

private theorem atIndex {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) (j : Fin xs.length) :
    bitDecode (frameAt (encodeNat j.val) x) = some (xs.get j) := by
  simpa only [decode_encodeNat, List.get_eq_getElem] using
    frameAt_decode h (j := encodeNat j.val) (by simp)

private abbrev Pos (i : Input) (j : Job i) := Fin (i.1.2.1.get j).length
private def proposal (q : Bits) (i : Input) (t : Task i.1) := decodeNat (start q t.1 t.2)

variable (p : Parsed q i L)
include p

private theorem rowDecode (j : Job i) : bitDecode (row q j) = some (i.1.2.1.get j) :=
  atIndex p.rows j

private theorem info (hd : i.2.1.length = i.1.2.1.length) (j : Job i) :
    decodeNat (firstFrame (dates q j)) = releaseDate i j ∧
    decodeNat (firstFrame (afterFrame (dates q j))) = dueDate i j ∧
    decodeNat (afterFrame (afterFrame (dates q j))) = weight i j := by
  have hj : j.val < i.2.1.length := hd.symm ▸ j.isLt
  let d := i.2.1.get ⟨j.val, hj⟩
  obtain ⟨ha, hb⟩ := decode_pair_fields (a := d.1) (b := d.2) (atIndex p.data ⟨j.val, hj⟩)
  obtain ⟨hc, he⟩ := decode_pair_fields (a := d.2.1) (b := d.2.2) hb
  unfold releaseDate dueDate weight
  rw [List.getD_eq_getElem _ _ hj]
  exact ⟨Option.some.inj ha, Option.some.inj hc, Option.some.inj he⟩

private theorem operation (j : Job i) (l : Pos i j) :
    decodeNat (machine q j l) = taskProcessor i.1 ⟨j, l⟩ ∧
    decodeNat (finish q j l) = proposal q i ⟨j, l⟩ + taskLength i.1 ⟨j, l⟩ := by
  obtain ⟨ha, hb⟩ := decode_pair_fields (a := taskLength i.1 ⟨j, l⟩)
    (b := taskProcessor i.1 ⟨j, l⟩) (atIndex (rowDecode p j) l)
  refine ⟨Option.some.inj hb, ?_⟩
  rw [finish, decode_encodeNat]
  exact congrArg (decodeNat (start q j l) + ·) (Option.some.inj ha)

private theorem edge_iff (a b : Job i) : edge q a b = true ↔ Prec i.2.2 a b := by
  unfold edge Prec
  rw [anyF_decode p.pairs (Q := fun e => decide (e.1 = a.val) && decide (e.2 = b.val))]
  · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨⟨_, _⟩, hm, rfl, rfl⟩ => hm, fun hm => ⟨_, hm, rfl, rfl⟩⟩
  · rintro w ⟨u, v⟩ hw
    obtain ⟨hu, hv⟩ := decode_pair_fields hw
    rw [show decodeNat (firstFrame w) = u from Option.some.inj hu,
      show decodeNat (afterFrame w) = v from Option.some.inj hv]

private theorem one_iff (hd : i.2.1.length = i.1.2.1.length) (j : Job i) :
    oneJob q j = true ↔ (0 < (i.1.2.1.get j).length ∧
      releaseDate i j ≤ decodeNat (start q j 0)) ∧ ∀ l ∈ L, localTest j q l = true := by
  unfold oneJob
  rw [allF_decode p.ids (Q := localTest j q) (fun b a hb => by
    rw [show decodeNat b = a from Option.some.inj hb])]
  simp only [Bool.and_eq_true, frameLt_decode (rowDecode p j), decode_encodeNat,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
    (info p hd j).1, List.all_eq_true]

private theorem two_iff (a b : Job i) : twoJobs q a b = true ↔
    ∀ l ∈ L, ∀ r ∈ L, pairTest a b q l r = true := by
  unfold twoJobs
  rw [allF_decode p.ids (Q := fun l => L.all (pairTest a b q l))]
  · simp only [List.all_eq_true]
  · intro x l hx
    refine allF_decode p.ids fun y r hy => ?_
    rw [firstFrame_delimit, afterFrame_delimit, show decodeNat x = l from Option.some.inj hx,
      show decodeNat y = r from Option.some.inj hy]

private theorem local_iff (j : Job i) (l : Pos i j) :
    localTest j q l = true ↔
      (1 ≤ taskProcessor i.1 ⟨j, l⟩ ∧ taskProcessor i.1 ⟨j, l⟩ ≤ i.1.1) ∧
      ∀ r : Pos i j, r.val = l.val + 1 → (r.val ∈ L ∧
        taskProcessor i.1 ⟨j, l⟩ ≠ taskProcessor i.1 ⟨j, r⟩) ∧
        proposal q i ⟨j, l⟩ + taskLength i.1 ⟨j, l⟩ ≤ proposal q i ⟨j, r⟩ := by
  simp only [localTest, frameLt_decode (rowDecode p j), decode_encodeNat, l.isLt,
    decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, p.machines,
    (operation p j l).1, (operation p j l).2, listed, ClosureCertificatesRaw.natMemRaw_eq p.ids,
    List.contains_iff_mem]
  refine and_congr (and_congr Iff.rfl not_lt) ?_
  rw [← imp_iff_not_or]
  constructor
  · rintro h ⟨r, hr⟩ rfl
    obtain ⟨⟨hm, hn⟩, he⟩ := h hr
    rw [(operation p j ⟨_, hr⟩).1] at hn
    exact ⟨⟨hm, hn⟩, not_lt.mp he⟩
  · intro h hr
    obtain ⟨⟨hm, hn⟩, he⟩ := h ⟨_, hr⟩ rfl
    rw [← (operation p j ⟨_, hr⟩).1] at hn
    exact ⟨⟨hm, hn⟩, not_lt.mpr he⟩

private theorem pair_iff (a b : Job i) (l : Pos i a) (r : Pos i b) :
    pairTest a b q l r = true ↔
      (taskProcessor i.1 ⟨a, l⟩ = taskProcessor i.1 ⟨b, r⟩ →
        (proposal q i ⟨a, l⟩ = proposal q i ⟨b, r⟩ → (⟨a, l⟩ : Task i.1) = ⟨b, r⟩) ∧
        (proposal q i ⟨a, l⟩ < proposal q i ⟨b, r⟩ →
          proposal q i ⟨a, l⟩ + taskLength i.1 ⟨a, l⟩ ≤ proposal q i ⟨b, r⟩)) ∧
      (Prec i.2.2 a b ∧ (i.1.2.1.get a).length = l.val + 1 →
        proposal q i ⟨a, l⟩ + taskLength i.1 ⟨a, l⟩ ≤ proposal q i ⟨b, r⟩) := by
  have same : (a.val = b.val ∧ l.val = r.val) ↔ (⟨a, l⟩ : Task i.1) = ⟨b, r⟩ := by
    constructor
    · rintro ⟨hab, hlr⟩
      obtain rfl := Fin.ext hab
      rw [Fin.ext hlr]
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
  simp only [pairTest, frameLt_decode (rowDecode p a), frameLt_decode (rowDecode p b),
    decode_encodeNat, l.isLt, r.isLt, decide_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, (operation p a l).1, (operation p b r).1, (operation p a l).2,
    lastAt, frameCountEq_decode (rowDecode p a), edge_iff p a b, same, ← imp_iff_not_or,
    ne_eq, proposal]
  simp only [Nat.not_lt]

private theorem count_of_inspect {k : ℕ} (h : inspectShop k q = true) :
    i.1.2.1.length = k := by
  simp only [inspectShop, Bool.and_eq_true, frameCountEq_decode p.rows, decode_encodeNat,
    decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

private theorem inspect_iff : inspectShop i.1.2.1.length q = true ↔
    i.2.1.length = i.1.2.1.length ∧ 0 < i.1.1 ∧ 0 ∈ L ∧
    (∀ e ∈ i.2.2, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length) ∧
    (∀ a : Job i, ¬Prec i.2.2 a a ∧ oneJob q a = true ∧
      ∀ b : Job i, twoJobs q a b = true ∧
        ∀ c : Job i, Prec i.2.2 a b → Prec i.2.2 b c → Prec i.2.2 a c) ∧
    (∑ j : Job i, charge q j) ≤ i.1.2.2 := by
  unfold inspectShop listed
  rw [allF_decode p.pairs (Q := fun e => decide (e.1 < i.1.2.1.length) &&
    decide (e.2 < i.1.2.1.length))]
  · have each {k : ℕ} (f : Fin k → Bool) : allJobs k f = true ↔ ∀ j, f j = true :=
      decide_eq_true_iff
    simp only [frameCountEq_decode p.rows, frameCountEq_decode p.data, p.machines, p.budget,
      ClosureCertificatesRaw.natMemRaw_eq p.ids, decode_encodeNat, each, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
      List.contains_iff_mem, List.all_eq_true, edge_iff p, ← imp_iff_not_or, and_imp,
      Nat.not_lt, true_and, and_assoc]
  · rintro x ⟨u, v⟩ hx
    obtain ⟨hu, hv⟩ := decode_pair_fields hx
    rw [show decodeNat (firstFrame x) = u from Option.some.inj hu,
      show decodeNat (afterFrame x) = v from Option.some.inj hv]

private def Covers (i : Input) (L : List ℕ) := ∀ j : Job i, ∀ l : Pos i j, l.val ∈ L

private theorem covers_of_tests (hd : i.2.1.length = i.1.2.1.length) (hz : 0 ∈ L)
    (h : ∀ j : Job i, oneJob q j = true) : Covers i L := by
  rintro j ⟨l, hl⟩
  change l ∈ L
  induction l with
  | zero => exact hz
  | succ l ih =>
    have hlt := Nat.lt_of_succ_lt hl
    have htest := ((one_iff p hd j).mp (h j)).2 l (ih hlt)
    exact (((local_iff p j ⟨l, hlt⟩).mp htest).2 ⟨_, hl⟩ rfl).1.1

private theorem cost_eq (hw : WellFormed i.1.2.1.length i) (hc : Covers i L)
    {C : Job i → ℕ} (hs : IsSchedule i (proposal q i) C) :
    (∑ j : Job i, charge q j) =
      ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < C j), weight i j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := info p hw.2.2.2.2.2.1 j
  unfold charge
  rw [anyF_decode p.ids (Q := fun l => lastAt q j l &&
    decide (decodeNat (firstFrame (afterFrame (dates q j))) < decodeNat (finish q j l)))]
  · rw [hd.2.2]
    refine if_congr ?_ rfl rfl
    simp only [List.any_eq_true, Bool.and_eq_true, lastAt, frameCountEq_decode (rowDecode p j),
      decode_encodeNat, decide_eq_true_eq, hd.2.1]
    constructor
    · rintro ⟨l, -, he, hlt⟩
      have hl : l < (i.1.2.1.get j).length := by omega
      rw [hs.2.2.2.2.1 j ⟨l, hl⟩ he.symm, ← (operation p j ⟨l, hl⟩).2]
      exact hlt
    · intro hlt
      have hpos := List.length_pos_iff.mpr (hw.2.2.1 _ (List.get_mem _ j))
      let l : Pos i j := ⟨(i.1.2.1.get j).length - 1, by omega⟩
      have he : l.val + 1 = (i.1.2.1.get j).length := Nat.sub_add_cancel hpos
      refine ⟨_, hc j l, he.symm, ?_⟩
      rw [(operation p j l).2, ← hs.2.2.2.2.1 j l he]
      exact hlt
  · intro x a hx
    rw [show decodeNat x = a from Option.some.inj hx]

private theorem sound {k : ℕ} (h : inspectShop k q = true) :
    WellFormed k i ∧ JobShopFixedJobsWeightedLateJobsFeasible i := by
  obtain rfl := count_of_inspect p h
  obtain ⟨hd, hm, hz, he, hall, hcost⟩ := (inspect_iff p).mp h
  have hc := covers_of_tests p hd hz (fun j => (hall j).2.1)
  have hj (j : Job i) := (one_iff p hd j).mp (hall j).2.1
  have hop (j : Job i) (l : Pos i j) := (local_iff p j l).mp ((hj j).2 _ (hc j l))
  have ht (a b : Job i) (l : Pos i a) (r : Pos i b) := (pair_iff p a b l r).mp
    ((two_iff p a b).mp ((hall a).2.2 b).1 _ (hc a l) _ (hc b r))
  have hw : WellFormed i.1.2.1.length i := by
    refine ⟨rfl, hm, List.forall_mem_iff_get.mpr fun j => List.length_pos_iff.mp (hj j).1.1,
      List.forall_mem_iff_get.mpr fun j => List.forall_mem_iff_get.mpr fun l => (hop j l).1,
      List.forall_mem_iff_get.mpr fun j => ?_, hd, he, ?_⟩
    · exact List.isChain_iff_getElem.mpr fun l hl =>
        ((hop j ⟨l, Nat.lt_of_succ_lt hl⟩).2 ⟨_, hl⟩ rfl).1.2
    · exact { irrefl := fun a => (hall a).1, trans := fun a b => ((hall a).2.2 b).2 }
  let last (j : Job i) : Pos i j := ⟨(i.1.2.1.get j).length - 1, by
    have := (hj j).1.1
    omega⟩
  have hend (j : Job i) : (last j).val + 1 = (i.1.2.1.get j).length :=
    Nat.sub_add_cancel (hj j).1.1
  let C (j : Job i) := proposal q i ⟨j, last j⟩ + taskLength i.1 ⟨j, last j⟩
  have hs : IsSchedule i (proposal q i) C := by
    refine ⟨?_, ?_, fun j l r hr => ((hop j l).2 r hr).2, ?_, ?_, ?_⟩
    · rintro ⟨a, l⟩ ⟨b, r⟩ hmach
      exact ((ht a b l r).1 hmach).1
    · rintro ⟨b, r⟩ ⟨a, l⟩ hmach
      exact ((ht a b l r).1 hmach.symm).2
    · rintro j ⟨l, hl⟩ hn
      change l = 0 at hn
      subst l
      exact (hj j).1.2
    · intro j l hl
      have : l = last j := Fin.ext (by have := hend j; omega)
      subst l
      rfl
    · exact fun a b hab r => (ht a b (last a) r).2 ⟨hab, (hend a).symm⟩
  exact ⟨hw, _, _, hs, (cost_eq p hw hc hs).symm.trans_le hcost⟩

private theorem complete {k : ℕ} (hw : WellFormed k i) (hz : 0 ∈ L) (hc : Covers i L)
    {C : Job i → ℕ} (hs : IsSchedule i (proposal q i) C)
    (hcost : (∑ j ∈ Finset.univ.filter (fun j => dueDate i j < C j), weight i j) ≤ i.1.2.2) :
    inspectShop k q = true := by
  obtain rfl := hw.1
  have hd := hw.2.2.2.2.2.1
  have ho := hw.2.2.2.2.2.2
  refine (inspect_iff p).mpr ⟨hd, hw.2.1, hz, ho.1, ?_, (cost_eq p hw hc hs).trans_le hcost⟩
  intro a
  refine ⟨ho.2.irrefl a, (one_iff p hd a).mpr ?_, fun b =>
    ⟨(two_iff p a b).mpr ?_, ho.2.trans a b⟩⟩
  · have ha := List.length_pos_iff.mpr (hw.2.2.1 _ (List.get_mem _ a))
    refine ⟨⟨ha, hs.2.2.2.1 a ⟨0, ha⟩ rfl⟩, ?_⟩
    intro l _
    by_cases hl : l < (i.1.2.1.get a).length
    · refine (local_iff p a ⟨l, hl⟩).mpr ⟨hw.2.2.2.1 _ (List.get_mem _ a) _
        (List.get_mem _ ⟨l, hl⟩), ?_⟩
      rintro ⟨r, hr⟩ h
      change r = l + 1 at h
      subst r
      have hchain := hw.2.2.2.2.1 _ (List.get_mem _ a)
      exact ⟨⟨hc a ⟨_, hr⟩, List.isChain_iff_getElem.mp hchain l hr⟩,
        hs.2.2.1 a _ _ rfl⟩
    · simp only [localTest, frameLt_decode (rowDecode p a), decode_encodeNat, decide_eq_false hl,
        Bool.not_false, Bool.true_or]
  · intro l _ r _
    by_cases hl : l < (i.1.2.1.get a).length
    · by_cases hr : r < (i.1.2.1.get b).length
      · refine (pair_iff p a b ⟨l, hl⟩ ⟨r, hr⟩).mpr ⟨fun hm =>
          ⟨hs.1 _ _ hm, hs.2.1 _ _ hm.symm⟩, ?_⟩
        rintro ⟨hab, hend⟩
        rw [← hs.2.2.2.2.1 a ⟨l, hl⟩ hend.symm]
        exact hs.2.2.2.2.2 a b hab ⟨r, hr⟩
      · simp only [pairTest, frameLt_decode (rowDecode p b), decode_encodeNat, decide_eq_false hr,
          Bool.not_false, Bool.or_true, Bool.true_or]
    · simp only [pairTest, frameLt_decode (rowDecode p a), decode_encodeNat, decide_eq_false hl,
        Bool.not_false, Bool.true_or]

omit p

/-! ### Packaging the certificate -/

private def witness (x : Bits) (i : Input) (σ : Task i.1 → ℕ) : Bits :=
  delimit (bitEncode (List.range (x.length + 1))) ++ bitEncode (operationTimes i σ)

private theorem read_witness (x : Bits) (σ : Task i.1 → ℕ) :
    proposal (delimit x ++ witness x i σ) i = σ := by
  funext ⟨j, l⟩
  simp only [proposal, start, witness, afterFrame_delimit]
  let f (a : Job i) := List.ofFn fun r : Pos i a =>
    (σ ⟨a, r⟩, σ ⟨a, r⟩ + taskLength i.1 ⟨a, r⟩)
  have hj : bitDecode (frameAt (encodeNat j.val) (bitEncode (operationTimes i σ))) =
      some (f j) := by
    have h := atIndex (bitDecode_bitEncode (List.ofFn f)) ⟨j.val, by simp⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h
    exact h
  have hcell := atIndex hj ⟨l.val, by simp [f]⟩
  simp only [f, List.get_eq_getElem, List.getElem_ofFn] at hcell
  exact Option.some.inj (decode_pair_fields hcell).1

private theorem positions_cover {x : Bits} (hx : bitDecode x = some i) :
    Covers i (List.range (x.length + 1)) := by
  obtain ⟨s, _, rfl, hs, -⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨_, t, rfl, -, ht⟩ := decoded_pair_parts (a := i.1.1) (b := i.1.2) hs
  obtain ⟨b, _, rfl, hb, -⟩ := decoded_pair_parts (a := i.1.2.1) (b := i.1.2.2) ht
  have h := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hb
  intro j l
  have hj := (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
    (List.get_mem _ j))).trans h
  have hl := l.isLt
  rw [List.mem_range]
  simp only [List.length_append, length_delimit]
  omega

private def verify (k : ℕ) (z : Bits × Bits) : Bool :=
  (bitDecode (α := Input) z.1).isSome &&
    (bitDecode (α := List ℕ) (firstFrame z.2)).isSome &&
    inspectShop k (delimit z.1 ++ z.2)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hs := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list pairs) polyDecodable_nat)
  have ht := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hi : PolyDecodable Input := polyDecodable_prod hs (polyDecodable_prod ht pairs)
  have hg := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _
    (hw.comp polyFirstFrame))
  refine polyFromRaw (combine Bool.and hg (polyInspect (polyPack hx hw) k)) ?_
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

open Polynomial in
/-- **JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` belongs to NP
for every fixed `k : ℕ`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time (extending NP membership to arbitrary `k : ℕ`, not only `k ≥ 3`, is derived
here). -/
public theorem jobShopFixedJobsWeightedLateJobs_mem_NP (k : ℕ) :
    jobShopFixedJobsWeightedLateJobsDec k ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨C 2 * ((X + 1) * (C 2 * (X + 1) + 1)) + 1 + X * (C 24 * X + C 19),
    verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [jobShopFixedJobsWeightedLateJobsDec, verify, hx]
  | some i =>
    simp only [jobShopFixedJobsWeightedLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, D, hs, hc, hb⟩ := exists_short_schedule hx hw hf
      refine ⟨witness x i σ, ?_, ?_⟩
      · have h := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
          (by simp) (fun _ => List.mem_range.mp)
        simp only [witness, List.length_append, length_delimit, eval_add, eval_mul, eval_C,
          eval_X, eval_one]
        omega
      · have hp : Parsed (delimit x ++ witness x i σ) i (List.range (x.length + 1)) := by
          apply parse
          · rwa [firstFrame_delimit]
          · simp only [indices, afterFrame_delimit, witness, firstFrame_delimit,
              bitDecode_bitEncode]
        have ha := complete hp hw (by simp) (positions_cover hx) (C := D)
          (by rwa [read_witness]) hc
        simp only [verify, hx, Option.isSome_some, Bool.true_and, ha, Bool.and_true]
        simp only [witness, firstFrame_delimit, bitDecode_bitEncode, Option.isSome_some]
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hv.1
      exact sound (parse (by rwa [firstFrame_delimit] :
        bitDecode (firstFrame (delimit x ++ w)) = some i)
        (by simpa only [indices, afterFrame_delimit] using hL :
          bitDecode (indices (delimit x ++ w)) = some L)) hv.2

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
