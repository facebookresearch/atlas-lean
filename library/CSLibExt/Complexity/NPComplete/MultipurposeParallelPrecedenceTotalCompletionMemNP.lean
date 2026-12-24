/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Unit jobs on eligible parallel machines: NP membership for total completion time

The certificate lists a machine and a positive **completion** time per job. Distinct pairs
exclude collisions, and strict increase along arcs certifies acyclicity as well as precedence.
The second part of the certificate repeats the time column with its sum as a SUBSET-SUM
instance. Checking it with every item selected avoids iterating up to the binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity PolynomialEncoding FrameLoop StreamScan FrameCount Karp SSVerify
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw Bits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := MultipurposeParallelPrecedenceTotalCompletionInstance
private abbrev JobIndex (i : Input) := Fin i.1.2.1.length
private abbrev Slot := ℕ × ℕ

private def fits (m : ℕ) (job : List (ℕ × List ℕ)) (s : Slot) : Bool :=
  decide (job.length = 1) && decide (0 < s.2) && job.all fun o =>
    decide (o.1 = 1) && decide (s.1 ∈ o.2) && o.2.all fun a => decide (0 < a) && !decide (m < a)

private theorem fits_iff {m : ℕ} {job : List (ℕ × List ℕ)} {s : Slot} :
    fits m job s = true ↔ job.length = 1 ∧ 0 < s.2 ∧
      ∀ o ∈ job, o.1 = 1 ∧ s.1 ∈ o.2 ∧ ∀ a ∈ o.2, 1 ≤ a ∧ a ≤ m := by
  simp [fits, and_assoc, Nat.succ_le_iff]

private def Admissible (i : Input) (f : JobIndex i → Slot) : Prop :=
  0 < i.1.1 ∧ Function.Injective f ∧ (∀ j, fits i.1.1 (i.1.2.1.get j) (f j)) ∧
    (∀ a ∈ i.2, ∃ (h : a.1 < i.1.2.1.length) (k : a.2 < i.1.2.1.length),
      (f ⟨a.1, h⟩).2 < (f ⟨a.2, k⟩).2) ∧ (∑ j, (f j).2) ≤ i.1.2.2

-- Under the single-operation condition, projecting an operation to its job is a bijection.
private def jobEquiv (i : Input) (h : ∀ j : JobIndex i, (i.1.2.1.get j).length = 1) :
    Operation i.1 ≃ JobIndex i where
  toFun := Sigma.fst
  invFun j := ⟨j, ⟨0, by rw [h]; decide⟩⟩
  left_inv := by
    rintro ⟨j, k⟩
    have hk := h j
    apply Sigma.mk.inj_iff.mpr
    refine ⟨rfl, heq_of_eq ?_⟩
    apply Fin.ext
    change 0 = k.val
    omega
  right_inv _ := rfl

private theorem of_admissible {i : Input} {f : JobIndex i → Slot} (hf : Admissible i f) :
    WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  obtain ⟨hm, hinj, hfit, harcs, hsum⟩ := hf
  have fit (j) := fits_iff.mp (hfit j)
  have one (j) := (fit j).1
  let e := jobEquiv i one
  have op (t : Operation i.1) := (fit t.1).2.2 _ (List.get_mem _ t.2)
  have unit (t) : opLength i.1 t = 1 := (op t).1
  have pos (t : Operation i.1) := (fit t.1).2.1
  have inc {j k : JobIndex i} (h : Prec i.2 j k) : (f j).2 < (f k).2 := by
    obtain ⟨_, _, lt⟩ := harcs (j.val, k.val) h
    exact lt
  have path {j k : JobIndex i} (h : Relation.TransGen (Prec i.2) j k) : (f j).2 < (f k).2 := by
    induction h with
    | single h => exact inc h
    | tail _ h ih => exact lt_trans ih (inc h)
  refine ⟨⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, fun j h => (lt_irrefl _ (path h))⟩,
    fun t => (f t.1).1, fun t => (f t.1).2 - 1, ⟨fun t => (op t).2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.ne_nil_of_length_eq_add_one (one j)
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.ne_nil_of_mem ((fit j).2.2 o ho).2.1
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact ((fit j).2.2 o ho).2.2
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact ⟨one j, fun o ho => ((fit j).2.2 o ho).1⟩
  · intro a ha
    obtain ⟨h, k, _⟩ := harcs a ha
    exact ⟨h, k⟩
  · intro t u hne he _ _
    have hd : (f t.1).2 ≠ (f u.1).2 := fun h => hne (e.injective (hinj (Prod.ext he h)))
    simp only [unit]
    have := pos t
    have := pos u
    omega
  · intro j k l h
    have := one j
    omega
  · intro t u h
    have := inc h
    have := pos t
    simp only [unit]
    omega
  · refine le_of_eq_of_le (Fintype.sum_equiv e _ _ ?_) hsum
    intro t
    change _ = (f t.1).2
    rw [unit, Nat.sub_add_cancel (pos t)]

private theorem to_admissible {i : Input} (hw : WellFormed i)
    (hs : MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ f, Admissible i f := by
  obtain ⟨a, σ, ⟨ha, hn, _⟩, hp, hsum⟩ := hs
  have one (j : JobIndex i) := (hw.2.2.1 _ (List.get_mem _ j)).1
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hw.2.2.1 _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  let e := jobEquiv i one
  let f (j : JobIndex i) : Slot := (a (e.symm j), σ (e.symm j) + 1)
  refine ⟨f, hw.1, ?_, ?_, ?_, ?_⟩
  · intro j k he
    by_contra h
    obtain ⟨hm, ht⟩ := Prod.mk.inj he
    have H := hn (e.symm j) (e.symm k) (e.symm.injective.ne h) hm
      (by rw [unit]; decide) (by rw [unit]; decide)
    rw [unit, unit] at H
    omega
  · intro j
    refine fits_iff.mpr ⟨one j, Nat.succ_pos _, ?_⟩
    intro o ho
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have hk : (⟨j, k⟩ : Operation i.1) = e.symm j := e.injective (e.apply_symm_apply j).symm
    refine ⟨unit ⟨j, k⟩, ?_, hw.2.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k)⟩
    change a (e.symm j) ∈ eligible i.1 ⟨j, k⟩
    rw [hk]
    exact ha _
  · intro arc h
    obtain ⟨hj, hk⟩ := hw.2.2.2.1 arc h
    refine ⟨hj, hk, ?_⟩
    have H := hp (e.symm ⟨arc.1, hj⟩) (e.symm ⟨arc.2, hk⟩) h
    rw [unit] at H
    exact Nat.succ_lt_succ H
  · refine le_of_eq_of_le (Fintype.sum_equiv e.symm _ _ ?_) hsum
    intro j
    rw [unit]

/-! ### The two parts of the certificate -/

-- Count raw frames only after checking that each slot has a unique spelling.
private def slotCode (_ p : Bits) : Bool :=
  (undelimit p).isSome && !lastF false (firstFrame p) && !lastF false (afterFrame p)

private def slotTable (s : Bits) : Bool :=
  allF slotCode [] s && countCheck false s [true, true]

private theorem slotTable_iff (s : Bits) :
    slotTable s = true ↔ ∃ S : List Slot, s = bitEncode S ∧ S.Nodup := by
  constructor
  · intro hs
    unfold slotTable allF countCheck at hs
    cases hb : undelimitBlocks s with
    | none => simp [hb] at hs
    | some bs =>
      simp only [hb, Bool.and_eq_true, List.all_eq_true] at hs
      let readSlot (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))
      have restore : (bs.map readSlot).map bitEncode = bs := by
        rw [List.map_map]
        refine List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
        intro p hp
        have hc := hs.1 p hp
        simp only [slotCode, Bool.and_eq_true, Option.isSome_iff_exists] at hc
        obtain ⟨⟨⟨⟨u, v⟩, hu⟩, hl⟩, hr⟩ := hc
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu] at hl hr ⊢
        simp only [firstFrame_delimit, afterFrame_delimit] at hl hr
        change delimit (encodeNat (decodeNat (firstFrame _))) ++
          encodeNat (decodeNat (afterFrame _)) = _
        rw [firstFrame_delimit, afterFrame_delimit,
          (encodeNat_decodeNat_iff u).mpr (by simpa using hl),
          (encodeNat_decodeNat_iff v).mpr (by simpa using hr), id_eq]
      refine ⟨bs.map readSlot, ?_, List.Nodup.of_map bitEncode ?_⟩
      · change s = (((bs.map readSlot).map bitEncode).map delimit).flatten
        rw [restore]
        exact blocks_decode_sound hb
      rw [restore, List.nodup_iff_count_le_one]
      intro p
      by_cases hp : p ∈ bs
      · have h := hs.2 p hp
        simpa using h
      · simp [List.count_eq_zero_of_not_mem hp]
  · rintro ⟨S, rfl, hn⟩
    have he : undelimitBlocks (bitEncode S) = some (S.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    have inj : Function.Injective (bitEncode (α := Slot)) := by
      intro a b h
      simpa only [bitDecode_bitEncode, Option.some.injEq] using
        congrArg (bitDecode (α := Slot)) h
    simp only [slotTable, allF, countCheck, he, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro p hp
      obtain ⟨⟨m, t⟩, _, rfl⟩ := List.mem_map.mp hp
      change slotCode [] (delimit (encodeNat m) ++ encodeNat t) = true
      simp [slotCode, undelimit_delimit, lastF_encodeNat]
    · intro p hp
      have h := List.nodup_iff_count_eq_one.mp (hn.map inj) p hp
      simp [h]

-- A mask as long as the entire tape selects every entry, even when there are no jobs.
private def timeTape (z : Bits) : Bool := ssCheck z (List.replicate z.length true)

private theorem timeTape_iff (z : Bits) :
    timeTape z = true ↔ ∃ ts : List ℕ, z = delimit (encodeNat ts.sum) ++ bitEncode ts := by
  have enc (ts : List ℕ) (b : ℕ) : encodeSS ts b = delimit (encodeNat b) ++ bitEncode ts := by
    change _ = _ ++ ((ts.map encodeNat).map delimit).flatten
    rw [encodeSS, List.flatMap_def, List.map_map]
    rfl
  have spec (ts : List ℕ) (b : ℕ) : timeTape (encodeSS ts b) = true ↔ ts.sum = b := by
    rw [timeTape, ssCheck_encode, SSVerifierSum.pick_all]
    exact (length_le_flatMap ts).trans (by simp [encodeSS])
  constructor
  · intro hz
    cases hd : decodeSS z with
    | none => simp [timeTape, ssCheck, hd] at hz
    | some p =>
      obtain ⟨ts, b⟩ := p
      rw [← decodeSS_eq_some.mp hd] at hz ⊢
      exact ⟨ts, by rw [(spec ts b).mp hz, enc]⟩
  · rintro ⟨ts, rfl⟩
    rw [← enc, spec]

/-! ### Checking the input against the two columns -/

private def checkOp (ctx o : Bits) : Bool :=
  decide (decodeNat (firstFrame o) = decodeNat [true]) &&
    anyF (fun p a => decide (decodeNat p = decodeNat a)) (afterFrame ctx) (afterFrame o) &&
    allF (fun m a => decide (decodeNat [] < decodeNat a) && !decide (decodeNat m < decodeNat a))
      (firstFrame ctx) (afterFrame o)

private def checkJob (m job s : Bits) : Bool :=
  frameCountEq [true] job && decide (decodeNat [] < decodeNat (afterFrame s)) &&
    allF checkOp (delimit m ++ firstFrame s) job

private def checkArc (t a : Bits) : Bool :=
  frameLt (firstFrame a) t && frameLt (afterFrame a) t &&
    decide (decodeNat (frameAt (firstFrame a) t) < decodeNat (frameAt (afterFrame a) t))

private def checkColumn (_ s t : Bits) : Bool := decide (decodeNat (afterFrame s) = decodeNat t)

private def inspectSchedule (x s z : Bits) : Bool :=
  let m := firstFrame (firstFrame x)
  let rest := afterFrame (firstFrame x)
  decide (decodeNat [] < decodeNat m) &&
    all2 checkJob m (firstFrame rest) s && all2 checkColumn [] s (afterFrame z) &&
    allF checkArc (afterFrame z) (afterFrame x) &&
    !decide (decodeNat (afterFrame rest) < decodeNat (firstFrame z))

private def accepts (x s z : Bits) : Bool :=
  slotTable s && timeTape z && inspectSchedule x s z

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && accepts q.1 (firstFrame q.2) (afterFrame q.2)

private theorem checkJob_eq {m job s : Bits} {M : ℕ} {J : List (ℕ × List ℕ)} {S : Slot}
    (hm : bitDecode m = some M) (hj : bitDecode job = some J) (hs : bitDecode s = some S) :
    checkJob m job s = fits M J S := by
  obtain ⟨ha, ht⟩ := decode_pair_fields hs
  change some (decodeNat m) = some M at hm
  change some (decodeNat (firstFrame s)) = some S.1 at ha
  change some (decodeNat (afterFrame s)) = some S.2 at ht
  unfold checkJob fits
  rw [frameCountEq_decode hj, Option.some.inj ht]
  congr 1
  refine allF_decode hj ?_
  intro p o ho
  obtain ⟨hu, hl⟩ := decode_pair_fields ho
  change some (decodeNat (firstFrame p)) = some o.1 at hu
  simp only [checkOp, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu]
  rw [anyF_decode (Q := fun a => decide (S.1 = a)) hl (by
    intro b a h
    change some (decodeNat b) = some a at h
    rw [Option.some.inj h, Option.some.inj ha])]
  have hmem : (o.2.any fun a => decide (S.1 = a)) = decide (S.1 ∈ o.2) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [hmem]
  congr 1
  refine allF_decode hl ?_
  intro b a h
  change some (decodeNat b) = some a at h
  rw [Option.some.inj h, Option.some.inj hm]
  rfl

private theorem arcs_iff {as : Bits} {A : List (ℕ × ℕ)} (ha : bitDecode as = some A)
    {n : ℕ} (t : Fin n → ℕ) :
    allF checkArc (bitEncode (List.ofFn t)) as = true ↔
      ∀ a ∈ A, ∃ (h : a.1 < n) (k : a.2 < n), t ⟨a.1, h⟩ < t ⟨a.2, k⟩ := by
  let Q (a : ℕ × ℕ) := if h : a.1 < n then
    if k : a.2 < n then decide (t ⟨a.1, h⟩ < t ⟨a.2, k⟩) else false else false
  have ht := bitDecode_bitEncode (List.ofFn t)
  rw [allF_decode (Q := Q) ha, List.all_eq_true]
  · refine forall_congr' fun a => forall_congr' fun _ => ?_
    by_cases h : a.1 < n <;> by_cases k : a.2 < n <;> simp [Q, h, k]
  intro p a hp
  obtain ⟨hu, hv⟩ := decode_pair_fields hp
  change some (decodeNat (firstFrame p)) = some a.1 at hu
  change some (decodeNat (afterFrame p)) = some a.2 at hv
  obtain ⟨u, v⟩ := a
  obtain rfl := Option.some.inj hu
  obtain rfl := Option.some.inj hv
  simp only [checkArc, frameLt_decode ht, List.length_ofFn, Q]
  split
  · next h =>
      split
      · next k =>
          have l := frameAt_decode ht (j := firstFrame p) (by simpa using h)
          have r := frameAt_decode ht (j := afterFrame p) (by simpa using k)
          simp only [List.getElem_ofFn] at l r
          simp [h, k, Option.some.inj l, Option.some.inj r]
      · next k => simp [k]
  · next h => simp [h]

private theorem jobs_iff {m js : Bits} {i : Input} (hm : bitDecode m = some i.1.1)
    (hj : bitDecode js = some i.1.2.1) (S : List Slot) :
    all2 checkJob m js (bitEncode S) = true ↔
      ∃ f : JobIndex i → Slot, S = List.ofFn f ∧ ∀ j, fits i.1.1 (i.1.2.1.get j) (f j) := by
  rw [all2_decode (Q := fits i.1.1) hj (bitDecode_bitEncode S)
    (fun _ _ _ _ a b => checkJob_eq hm a b), Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨fun j => S[j.val]'(hlen ▸ j.isLt), ?_, ?_⟩
    · apply List.ext_getElem (by simp [hlen])
      intro k hk hk'
      simp
    · intro j
      have hz : j.val < (i.1.2.1.zip S).length := by simp [← hlen]
      have := h _ (List.getElem_mem hz)
      rw [List.getElem_zip] at this
      exact this
  · rintro ⟨f, rfl, h⟩
    refine ⟨by simp, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, List.getElem_ofFn]
    exact h ⟨k, by simpa using hk⟩

private theorem column_iff (S : List Slot) (ts : List ℕ) :
    all2 checkColumn [] (bitEncode S) (bitEncode ts) = true ↔ ts = S.map Prod.snd := by
  rw [all2_decode (Q := fun s t => decide (s.2 = t)) (bitDecode_bitEncode S)
    (bitDecode_bitEncode ts) (by
      intro p q s t hs ht
      unfold checkColumn
      rw [Option.some.inj (decode_pair_fields hs).2, Option.some.inj ht])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, h⟩
    apply List.ext_getElem (by simp [hlen])
    intro k hk hk'
    have hz : k < (S.zip ts).length := by simp [hlen, hk]
    have := h _ (List.getElem_mem hz)
    rw [List.getElem_zip] at this
    rw [List.getElem_map]
    exact this.symm
  · rintro rfl
    refine ⟨by simp, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, List.getElem_map]

private def tapeFor (ts : List ℕ) := delimit (encodeNat ts.sum) ++ bitEncode ts

private theorem accepts_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) (s z : Bits) :
    accepts x s z = true ↔ ∃ f, Admissible i f ∧ s = bitEncode (List.ofFn f) ∧
      z = tapeFor (List.ofFn fun j => (f j).2) := by
  obtain ⟨hmp, ha⟩ := decode_pair_fields hx
  obtain ⟨hm, hr⟩ := decode_pair_fields hmp
  obtain ⟨hj, hk⟩ := decode_pair_fields hr
  have core (S : List Slot) (ts : List ℕ) :
      inspectSchedule x (bitEncode S) (tapeFor ts) = true ↔
        0 < i.1.1 ∧ (∃ f : JobIndex i → Slot, S = List.ofFn f ∧
          ∀ j, fits i.1.1 (i.1.2.1.get j) (f j)) ∧ ts = S.map Prod.snd ∧
          allF checkArc (bitEncode ts) (afterFrame x) ∧ ts.sum ≤ i.1.2.2 := by
    simp only [inspectSchedule, tapeFor, afterFrame_delimit, firstFrame_delimit,
      Bool.and_eq_true, jobs_iff hm hj, column_iff, Option.some.inj hm, Option.some.inj hk,
      decode_encodeNat, decide_eq_true_eq, and_assoc]
    simp [show decodeNat [] = 0 from rfl]
  rw [accepts, Bool.and_eq_true, Bool.and_eq_true, slotTable_iff, timeTape_iff]
  constructor
  · rintro ⟨⟨⟨S, rfl, hn⟩, ⟨ts, rfl⟩⟩, h⟩
    obtain ⟨hpos, ⟨f, rfl, hf⟩, rfl, harc, hb⟩ := (core S ts).mp h
    rw [List.map_ofFn] at harc hb ⊢
    rw [List.sum_ofFn] at hb
    exact ⟨f, ⟨hpos, List.nodup_ofFn.mp hn, hf, (arcs_iff ha _).mp harc, hb⟩, rfl, rfl⟩
  · rintro ⟨f, ⟨hpos, hinj, hf, harc, hb⟩, rfl, rfl⟩
    refine ⟨⟨⟨_, rfl, List.nodup_ofFn.mpr hinj⟩, ⟨_, rfl⟩⟩, (core _ _).mpr ?_⟩
    exact ⟨hpos, ⟨f, rfl, hf⟩, List.map_ofFn.symm, (arcs_iff ha _).mpr harc,
      by rw [List.sum_ofFn]; exact hb⟩

/-! ### Complexity on all bit strings -/

private theorem polySlotTable {s : Bits → Bits} (hs : IsPolyTime s) :
    IsPolyTime fun x => slotTable (s x) := by
  have canon : IsPolyTime (fun p => !lastF false p) := by
    let step (_ : Bool) (b : Bool) : Bool × Bits := (!b, [])
    have eq (p : Bits) (b : Bool) : scan step (fun q => [!q]) b p = [!lastF b p] := by
      induction p generalizing b with
      | nil => rfl
      | cons u p ih => simp [scan, step, ih, lastF]
    have h := polyHead (polyScan step (fun q => [!q]) false)
    simpa [eq] using h
  have p := polyAfterFrame
  exact combine Bool.and (polyAllF (P := slotCode)
    (combine Bool.and (combine Bool.and (p.comp polyUndelimitIsSome)
      ((p.comp polyFirstFrame).comp canon)) ((p.comp polyAfterFrame).comp canon))
    (polyConst []) hs) ((polyPair hs (polyConst [true, true])).comp (isPolyTime_countCheck false))

private theorem polyTimeTape {z : Bits → Bits} (hz : IsPolyTime z) :
    IsPolyTime fun x => timeTape (z x) := by
  let tick (_ : Unit) (_ : Bool) : Unit × Bits := ((), [true])
  have eq (p : Bits) : scan tick (fun _ => []) () p = List.replicate p.length true := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [scan, tick, ih, List.replicate_succ]
  have h := (polyPair hz (hz.comp (polyScan tick (fun _ => []) ()))).comp isPolyTime_ssCheck
  simpa only [Function.comp_def, eq, timeTape] using h

private theorem polyInspect {x s z : Bits → Bits} (hx : IsPolyTime x) (hs : IsPolyTime s)
    (hz : IsPolyTime z) : IsPolyTime fun b => inspectSchedule (x b) (s b) (z b) := by
  have left := polyFirstFrame
  have right := polyAfterFrame
  have fst := right.comp left
  have snd := right.comp right
  have zero := polyConst []
  have one := polyConst [true]
  have op : IsPolyTime fun b => checkOp (firstFrame b) (afterFrame b) :=
    combine Bool.and (combine Bool.and (polyNatEq fst one)
      (polyAnyF (P := fun p a => decide (decodeNat p = decodeNat a))
        (polyNatEq left right) (left.comp right) snd))
      (polyAllF (P := fun m a => decide (decodeNat [] < decodeNat a) &&
        !decide (decodeNat m < decodeNat a))
        (combine Bool.and (polyNatLt zero right) (polyNotB (polyNatLt left right)))
        (left.comp left) snd)
  have job : IsPolyTime fun b => checkJob (firstFrame b) (firstFrame (afterFrame b))
      (afterFrame (afterFrame b)) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq one fst)
      (polyNatLt zero (snd.comp right)))
      (polyAllF (P := checkOp) op (polyPack left (snd.comp left)) fst)
  have arc : IsPolyTime fun b => checkArc (firstFrame b) (afterFrame b) :=
    combine Bool.and (combine Bool.and (polyFrameLt fst left) (polyFrameLt snd left))
      (polyNatLt (polyFrameAt fst left) (polyFrameAt snd left))
  have m := (hx.comp left).comp left
  have rest := (hx.comp left).comp right
  have t := hz.comp right
  have jobs := polyAll2 (P := checkJob) job m (rest.comp left) hs
  have col := polyAll2 (P := checkColumn) (polyNatEq (fst.comp right) snd) zero hs t
  have arcs := polyAllF (P := checkArc) arc t (hx.comp right)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt zero m) jobs) col) arcs)
    (polyNotB (polyNatLt (rest.comp right) (hz.comp left)))

private theorem verifier_polynomial : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have s := w.comp polyFirstFrame
  have z := w.comp polyAfterFrame
  have nat := polyDecodable_nat
  have jobs := polyDecodable_list (polyDecodable_list (polyDecodable_prod nat
    (polyDecodable_list nat)))
  have inst : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod nat (polyDecodable_prod jobs nat))
    (polyDecodable_list (polyDecodable_prod nat nat))
  have h := combine Bool.and (inst _ x) (combine Bool.and
    (combine Bool.and (polySlotTable s) (polyTimeTape z)) (polyInspect x s z))
  apply polyFromRaw h
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

open Polynomial BinaryNatEncoding

-- The bound is in the bit length of the actual input, not the magnitudes of m or K.
private theorem certificate_length {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {f : JobIndex i → Slot} (hf : Admissible i f) :
    (delimit (bitEncode (List.ofFn f)) ++ tapeFor (List.ofFn fun j => (f j).2)).length ≤
      (C 24 * (X + 1) ^ 2 : Polynomial ℕ).eval x.length := by
  have hmp := (decode_pair_fields hx).1
  obtain ⟨hm, hr⟩ := decode_pair_fields hmp
  have hk := (decode_pair_fields hr).2
  have hn := decoded_middle_list_length_le hmp
  have hl := length_frames x
  have hm' := FramedCNF.length_normalizeNat_le (firstFrame (firstFrame x))
  have hk' := FramedCNF.length_normalizeNat_le (afterFrame (afterFrame (firstFrame x)))
  rw [FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hm, length_encodeNat] at hm'
  rw [FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hk, length_encodeNat] at hk'
  have := length_frames (firstFrame x)
  have := length_frames (afterFrame (firstFrame x))
  have n : i.1.2.1.length ≤ x.length := hn.trans (by omega)
  have m : i.1.1.size ≤ x.length + 1 := hm'.trans (by omega)
  have k : i.1.2.2.size ≤ x.length + 1 := hk'.trans (by omega)
  let ts := List.ofFn fun j => (f j).2
  have total : ts.sum ≤ i.1.2.2 := by
    unfold ts
    rw [List.sum_ofFn]
    exact hf.2.2.2.2
  have time (t : ℕ) (ht : t ∈ ts) : t.size ≤ x.length + 1 :=
    (Nat.size_le_size ((List.le_sum_of_mem ht).trans total)).trans k
  have machine (j : JobIndex i) : (f j).1.size ≤ x.length + 1 := by
    obtain ⟨h, _, H⟩ := fits_iff.mp (hf.2.2.1 j)
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_eq_add_one h)
    obtain ⟨_, ha, hb⟩ := H o ho
    exact (Nat.size_le_size (hb _ ha).2).trans m
  have slots : (bitEncode (List.ofFn f)).length ≤ x.length * (6 * x.length + 9) := by
    change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (6 * x.length + 9) ?_).trans ?_
    · intro a ha
      simp only [List.mem_map, List.mem_ofFn] at ha
      obtain ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ha
      rw [length_delimit, bitEncode_pair_nat_length]
      have := machine j
      have := time (f j).2 (List.mem_ofFn.mpr ⟨j, rfl⟩)
      omega
    · simpa only [List.length_map, List.length_ofFn, smul_eq_mul] using
        Nat.mul_le_mul_right (6 * x.length + 9) n
  have times := (list_nat_encode_length_le ts _ time).trans
    (Nat.mul_le_mul_right _ (show ts.length ≤ x.length by simpa [ts] using n))
  have sumSize := (Nat.size_le_size total).trans k
  change (delimit (bitEncode (List.ofFn f)) ++ tapeFor ts).length ≤ _
  simp only [tapeFor, List.length_append, length_delimit, length_encodeNat, eval_mul, eval_C,
    eval_pow, eval_add, eval_X, eval_one]
  nlinarith

/-- **`PMPM|prec; pᵢ = 1|∑Cᵢ` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelPrecedenceTotalCompletion_mem_NP :
    multipurposeParallelPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  refine ⟨C 24 * (X + 1) ^ 2, verify, verifier_polynomial, fun x => ?_⟩
  unfold multipurposeParallelPrecedenceTotalCompletionDec
  cases hx : bitDecode (α := Input) x with
  | none => simp [verify, hx]
  | some i =>
    simp only [decide_eq_true_eq, verify, hx, Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨f, hf⟩ := to_admissible hw hs
      refine ⟨_, certificate_length hx hf, ?_⟩
      rw [firstFrame_delimit, afterFrame_delimit, accepts_iff hx]
      exact ⟨f, hf, rfl, rfl⟩
    · rintro ⟨w, _, hw⟩
      obtain ⟨_, hf, _, _⟩ := (accepts_iff hx _ _).mp hw
      exact of_admissible hf

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
