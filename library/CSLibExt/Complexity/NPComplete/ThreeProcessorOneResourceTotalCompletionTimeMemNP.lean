/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-!
# Three processors, one resource and a bound on total completion time

List the jobs in input order, each with its positive completion time and resource demand.
To check the two capacity constraints it suffices to visit the completion time of each job:
all tasks have length one, and unoccupied slots have zero load. This avoids a loop up to a
binary time bound. The certificate supplies the lists of summands and their totals, so the
same SUBSET-SUM check with all entries selected handles processor counts, resource loads and
the objective. The verifier checks each summand against its job, including zeros outside a slot.

`checkRaw_iff` identifies passing decoded certificates with `certificate J` for `Valid` job
lists `J`. The two directions `sound` and `complete` connect those lists with schedules.
Each of the linearly many tallies has one entry per job; each entry is bounded by its tally's
total, whose binary size is controlled by the input. This gives the cubic `certificate_size`
bound even for inputs with noncanonical binary fields.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime

open ResourceConstrainedScheduling
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.Karp.SSVerify (ssCheck pick ssCheck_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Inst := ResourceConstrainedSchedulingInstance
private abbrev Job := ℕ × ℕ
private abbrev Tally := ℕ × List ℕ
private abbrev Cert := List Job × Tally × List (Tally × Tally)
private abbrev Bits := List Bool

/-! ### Schedules as lists of jobs -/

private def tally (J : List Job) (f : Job → ℕ) : Tally := ((J.map f).sum, J.map f)

private def atTime (c : ℕ) (f : Job → ℕ) (j : Job) : ℕ := if j.1 = c then f j else 0

private def usage (J : List Job) (j : Job) : Tally × Tally :=
  (tally J (atTime j.1 fun _ => 1), tally J (atTime j.1 Prod.snd))

private def certificate (J : List Job) : Cert := (J, tally J Prod.fst, J.map (usage J))

private def Header (i : Inst) : Prop :=
  i.1 = 3 ∧ i.2.1 = 1 ∧ i.2.2.1.length = 1 ∧ 0 < bound i 0 ∧ 0 < i.2.2.2.2

private def Aligned (b : ℕ) (j : Job) (row : List ℕ) : Prop :=
  0 < j.1 ∧ row.length = 1 ∧ j.2 = row.getD 0 0 ∧ j.2 ≤ b

private def Fits (b : ℕ) (J : List Job) (j : Job) : Prop :=
  (usage J j).1.1 ≤ 3 ∧ (usage J j).2.1 ≤ b

private def Valid (i : Inst) (J : List Job) : Prop :=
  Header i ∧ List.Forall₂ (Aligned (bound i 0)) J i.2.2.2.1 ∧
    (J.map Prod.fst).sum ≤ i.2.2.2.2 ∧ ∀ j ∈ J, Fits (bound i 0) J j

private def jobs (i : Inst) (σ : Task i → ℕ) : List Job :=
  List.ofFn fun t => (σ t + 1, req i t 0)

private theorem slot_sum (i : Inst) (σ : Task i → ℕ) (u : ℕ) (f : Job → ℕ) :
    ((jobs i σ).map (atTime (u + 1) f)).sum =
      ∑ t ∈ running i σ u, f (σ t + 1, req i t 0) := by
  rw [jobs, List.map_ofFn, List.sum_ofFn, running, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, atTime]
  simp only [show σ t + 1 = u + 1 ↔ σ t ≤ u ∧ u < σ t + 1 by omega]

private theorem slot_fits (i : Inst) (σ : Task i → ℕ) (u d : ℕ) :
    Fits (bound i 0) (jobs i σ) (u + 1, d) ↔
      (running i σ u).card ≤ 3 ∧ ∑ t ∈ running i σ u, req i t 0 ≤ bound i 0 := by
  simp only [Fits, usage, tally, slot_sum, Finset.sum_const, smul_eq_mul, mul_one]

private theorem complete {i : Inst} (hw : ThreeProcessorOneResourceScheduling.WellFormed i)
    {σ : Task i → ℕ} (hp : ∀ u, (running i σ u).card ≤ i.1)
    (hr : ∀ u, ∀ k < i.2.1, ∑ t ∈ running i σ u, req i t k ≤ bound i k)
    (ht : ∑ t, (σ t + 1) ≤ i.2.2.2.2) : Valid i (jobs i σ) := by
  obtain ⟨⟨-, -, hl, hb, hrows, hk⟩, hm, hn⟩ := hw
  have hz : 0 < i.2.1 := by omega
  have hpos : 0 < bound i 0 := by
    rw [bound, List.getD_eq_getElem _ _ (hl.symm ▸ hz : 0 < i.2.2.1.length)]
    exact hb _ (List.getElem_mem _)
  refine ⟨⟨hm, hn, hl.trans hn, hpos, hk⟩, ?_, ?_, ?_⟩
  · refine List.forall₂_of_length_eq_of_get (by simp [jobs]) fun t h₁ h₂ => ?_
    have h := hrows _ (List.getElem_mem h₂)
    simp only [List.get_eq_getElem, jobs, List.getElem_ofFn, Aligned, req,
      List.getD_eq_getElem _ _ h₂]
    exact ⟨Nat.succ_pos _, h.1.trans hn, trivial, h.2 0 hz⟩
  · simpa only [jobs, List.map_ofFn, List.sum_ofFn, Function.comp_def] using ht
  · intro j hj
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hj
    exact (slot_fits i σ (σ t) _).2 ⟨(hp _).trans_eq hm, hr _ 0 hz⟩

private theorem sound {i : Inst} {J : List Job} (h : Valid i J) :
    ThreeProcessorOneResourceScheduling.WellFormed i ∧
      ThreeProcessorOneResourceTotalCompletionTimeFeasible i := by
  obtain ⟨⟨hm, hn, hl, hb, hk⟩, ha, ht, hf⟩ := h
  have hj (t : Task i) : t.val < J.length := ha.length_eq.symm ▸ t.isLt
  let σ : Task i → ℕ := fun t => (J[t.val]'(hj t)).1 - 1
  have he : J = jobs i σ := by
    refine List.ext_getElem (by rw [jobs, List.length_ofFn, ha.length_eq]) fun t h₁ h₂ => ?_
    have hrow : t < i.2.2.2.1.length := ha.length_eq ▸ h₁
    have a := ha.get h₁ hrow
    simp only [Aligned, List.get_eq_getElem] at a
    simp only [jobs, List.getElem_ofFn, σ, req, List.getD_eq_getElem _ _ hrow]
    exact Prod.ext (Nat.sub_add_cancel a.1).symm a.2.2.1
  have hs (u : ℕ) : (running i σ u).card ≤ 3 ∧
      ∑ t ∈ running i σ u, req i t 0 ≤ bound i 0 := by
    by_cases hu : (running i σ u).Nonempty
    · obtain ⟨t, ht'⟩ := hu
      have ht₁ := (Finset.mem_filter.mp ht').2
      have heu : σ t = u := by omega
      subst u
      rw [he] at hf
      exact (slot_fits i σ (σ t) (req i t 0)).1 (hf _ (List.mem_ofFn.mpr ⟨t, rfl⟩))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
  refine ⟨⟨⟨by omega, by omega, hl.trans hn.symm, ?_, ?_, hk⟩, hm, hn⟩, σ,
    fun u => (hs u).1.trans_eq hm.symm, fun u k hku => ?_, ?_⟩
  · obtain ⟨b, heq⟩ := List.length_eq_one_iff.mp hl
    simpa [bound, heq] using hb
  · intro row hrow
    obtain ⟨t, h₂, rfl⟩ := List.getElem_of_mem hrow
    have a := ha.get (hj ⟨t, h₂⟩) h₂
    refine ⟨a.2.1.trans hn.symm, fun k hku => ?_⟩
    rw [show k = 0 by omega]
    exact a.2.2.1.symm.trans_le a.2.2.2
  · rw [show k = 0 by omega]
    exact (hs u).2
  · rw [he, jobs, List.map_ofFn, List.sum_ofFn] at ht
    exact ht

/-! ### Verifying a tally on binary payloads -/

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {as : List α} {bs : List β}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) (R : α → β → Prop)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b →
      (P c p q = true ↔ R a b)) : all2 P c x y = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun p q a b hp hq => by
    rw [Bool.eq_iff_iff, h p q a b hp hq, decide_eq_true_eq]), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

-- The state is the last bit, initially true so that the empty payload stays empty.
private def canonical : Bits → Bits :=
  frameMap (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true

private theorem canonical_eq {x : Bits} {ns : List ℕ} (h : bitDecode x = some ns) :
    canonical x = bitEncode ns ∧ frameMarks x = List.replicate ns.length true := by
  have aux (p : Bits) (q : Bool) :
      scan (fun _ b => (b, [b])) (fun b => if b then [] else [true]) q p =
        if p.getLast?.getD q then p else p ++ [true] := by
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      rw [scan, ih]
      cases p with
      | nil => cases b <;> rfl
      | cons d p =>
        rw [List.getLast?_cons_cons]
        cases he : (d :: p).getLast? with
        | none => simp at he
        | some v => cases v <;> rfl
  have norm (p : Bits) :
      scan (fun _ b => (b, [b])) (fun b => if b then [] else [true]) true p =
        Cslib.Complexity.FramedCNF.normalizeNat p := by
    rw [aux, Cslib.Complexity.FramedCNF.normalizeNat]
    cases p.getLast? with
    | none => rfl
    | some b => cases b <;> rfl
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, canonical, frameMap_frames, frameMarks_frames,
    encode_decoded_nat_blocks, List.length_map]
  simp only [norm, and_self]

/-- The target followed by the summands has SUBSET-SUM framing. Normalise every number
before passing it to the stricter SUBSET-SUM decoder; make one selection bit per summand. -/
private def sumOK (s : Bits) : Bool := ssCheck (canonical s) (frameMarks (afterFrame s))

private theorem sumOK_iff {s : Bits} {n : ℕ} {ns : List ℕ} (hs : bitDecode s = some (n, ns)) :
    sumOK s = true ↔ ns.sum = n := by
  have hall : bitDecode s = some (n :: ns) := by
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hs
    rw [decode_list_delimit, hp, hr]
    rfl
  have enc : bitEncode (n :: ns) = Cslib.Complexity.Karp.encodeSS ns n := by
    change delimit (encodeNat n) ++ ((ns.map bitEncode).map delimit).flatten = _
    simp [Cslib.Complexity.Karp.encodeSS, List.flatMap_def, Function.comp_def]
  have full (l : List ℕ) : pick l (List.replicate l.length true) = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [pick, List.replicate_succ, ih]
  rw [sumOK, (canonical_eq hall).1, (canonical_eq (decode_pair_fields hs).2).2,
    enc, ssCheck_encode, full]

private def checkTally (f : Bits → Bits → Bits) (c js cap s : Bits) : Bool :=
  all2 (fun t j a => decide (decodeNat (f t j) = decodeNat a)) c js (afterFrame s) &&
    sumOK s && !decide (decodeNat cap < decodeNat (firstFrame s))

private theorem checkTally_iff {f : Bits → Bits → Bits} {c js cap s : Bits} {J : List Job}
    {S : Tally} (hj : bitDecode js = some J) (hs : bitDecode s = some S) (g : Job → ℕ)
    (h : ∀ p j, bitDecode p = some j → decodeNat (f c p) = g j) :
    checkTally f c js cap s = true ↔ (J.map g).sum ≤ decodeNat cap ∧ tally J g = S := by
  obtain ⟨n, ns⟩ := S
  obtain ⟨hn, hns⟩ := decode_pair_fields hs
  have he : decodeNat (firstFrame s) = n := Option.some.inj hn
  simp only [checkTally, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, sumOK_iff hs, he]
  rw [all2_iff hj hns (fun j a => g j = a) (fun p q j a hp hq => by
    rw [decide_eq_true_eq, h p j hp, show decodeNat q = a from Option.some.inj hq]),
    ← List.forall₂_map_left_iff (R := Eq) (f := g), List.forall₂_eq_eq_eq]
  simp only [tally, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, hle⟩
    exact ⟨hle, rfl, rfl⟩
  · rintro ⟨hle, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, hle⟩

private theorem polyCheckTally {f : Bits → Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (firstFrame (afterFrame s)))
    {c js cap t : Bits → Bits} (hc : IsPolyTime c) (hj : IsPolyTime js)
    (hb : IsPolyTime cap) (ht : IsPolyTime t) :
    IsPolyTime fun s => checkTally f (c s) (js s) (cap s) (t s) := by
  have ha := ht.comp polyAfterFrame
  have hn : IsPolyTime canonical := polyFrameMap _ _ _
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hs := (polyPair (ht.comp hn) (ha.comp hm)).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and
    (polyAll2 (P := fun t j a => decide (decodeNat (f t j) = decodeNat a))
      (polyNatEq hf (polyAfterFrame.comp polyAfterFrame)) hc hj ha) hs)
    (polyNotB (polyNatLt hb (ht.comp polyFirstFrame)))

/-! ### Checks on the fields of the instance and certificate -/

private def inSlot (f : Bits → Bits) (c j : Bits) : Bits :=
  if decide (decodeNat (firstFrame j) = decodeNat c) then f j else []

private def checkSlot (ctx j s : Bits) : Bool :=
  checkTally (inSlot fun _ => encodeNat 1) (firstFrame j) (afterFrame ctx)
      (encodeNat 3) (firstFrame s) &&
    checkTally (inSlot afterFrame) (firstFrame j) (afterFrame ctx) (firstFrame ctx) (afterFrame s)

private theorem checkSlot_iff {js b p s : Bits} {J : List Job} {j : Job} {S : Tally × Tally}
    (hj : bitDecode js = some J) (hp : bitDecode p = some j) (hs : bitDecode s = some S) :
    checkSlot (delimit b ++ js) p s = true ↔ Fits (decodeNat b) J j ∧ usage J j = S := by
  have ht : decodeNat (firstFrame p) = j.1 := Option.some.inj (decode_pair_fields hp).1
  have aux (f : Bits → Bits) (g : Job → ℕ)
      (hfg : ∀ q a, bitDecode q = some a → decodeNat (f q) = g a)
      (q : Bits) (a : Job) (ha : bitDecode q = some a) :
      decodeNat (inSlot f (firstFrame p) q) = atTime j.1 g a := by
    have hc : decodeNat (firstFrame q) = a.1 := Option.some.inj (decode_pair_fields ha).1
    simp only [inSlot, atTime, hc, ht, decide_eq_true_eq]
    split
    · exact hfg q a ha
    · rfl
  obtain ⟨s₁, s₂⟩ := S
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hs
  rw [checkSlot, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    checkTally_iff hj h₁ _ (aux (fun _ => encodeNat 1) (fun _ => 1) fun _ _ _ => rfl),
    checkTally_iff hj h₂ _ (aux afterFrame Prod.snd fun _ _ h =>
      Option.some.inj (decode_pair_fields h).2), decode_encodeNat]
  simp only [Fits, usage, tally, Prod.mk.injEq]
  tauto

private def checkRow (b j row : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame j)) && (frameCountEq (encodeNat 1) row &&
    (decide (decodeNat (afterFrame j) = decodeNat (firstFrame row)) &&
      !decide (decodeNat b < decodeNat (afterFrame j))))

private def checkFields (m r bs rows k js total slots : Bits) : Bool :=
  (decide (decodeNat m = 3) && (decide (decodeNat r = 1) &&
    (frameCountEq (encodeNat 1) bs && (decide (0 < decodeNat (firstFrame bs)) &&
      decide (0 < decodeNat k))))) &&
  (all2 checkRow (firstFrame bs) js rows &&
    (checkTally (fun _ => firstFrame) [] js k total &&
      all2 checkSlot (delimit (firstFrame bs) ++ js) js slots))

private theorem first_nat {x : Bits} {ns : List ℕ} (h : bitDecode x = some ns) :
    decodeNat (firstFrame x) = ns.getD 0 0 := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp]
  cases ps with
  | nil => rfl
  | cons p ps => simp

private theorem checkRow_iff {b p row : Bits} {j : Job} {R : List ℕ}
    (hp : bitDecode p = some j) (hr : bitDecode row = some R) :
    checkRow b p row = true ↔ Aligned (decodeNat b) j R := by
  have ht : decodeNat (firstFrame p) = j.1 := Option.some.inj (decode_pair_fields hp).1
  have hd : decodeNat (afterFrame p) = j.2 := Option.some.inj (decode_pair_fields hp).2
  simp [checkRow, Aligned, ht, hd, first_nat hr, frameCountEq_decode hr]

private def checkRaw (x w : Bits) : Bool :=
  let x₁ := afterFrame x
  let x₂ := afterFrame x₁
  let x₃ := afterFrame x₂
  checkFields (firstFrame x) (firstFrame x₁) (firstFrame x₂) (firstFrame x₃) (afterFrame x₃)
    (firstFrame w) (firstFrame (afterFrame w)) (afterFrame (afterFrame w))

private theorem checkRaw_iff {x w : Bits} {i : Inst} {C : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = true ↔ Valid i C.1 ∧ certificate C.1 = C := by
  obtain ⟨m, r, B, R, k⟩ := i
  obtain ⟨J, total, slots⟩ := C
  obtain ⟨hm, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hr, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hb, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hR, hk⟩ := decode_pair_fields hx₃
  obtain ⟨hj, hw₁⟩ := decode_pair_fields hw
  obtain ⟨ht, hs⟩ := decode_pair_fields hw₁
  change some (decodeNat _) = some m at hm
  change some (decodeNat _) = some r at hr
  change some (decodeNat _) = some k at hk
  simp only [checkRaw, checkFields, Bool.and_eq_true, decide_eq_true_eq,
    frameCountEq_decode hb, decode_encodeNat, Option.some.inj hm, Option.some.inj hr,
    Option.some.inj hk]
  rw [all2_iff hj hR (Aligned _) (fun _ _ _ _ hp hq => checkRow_iff hp hq),
    checkTally_iff (f := fun _ => firstFrame) hj ht Prod.fst
      (fun _ _ h => Option.some.inj (decode_pair_fields h).1),
    all2_iff hj hs (fun j s => Fits _ J j ∧ usage J j = s)
      (fun _ _ _ _ hp hq => checkSlot_iff hj hp hq), List.forall₂_and_left,
    ← List.forall₂_map_left_iff (R := Eq) (f := usage J), List.forall₂_eq_eq_eq,
    first_nat hb, Option.some.inj hk]
  simp only [Valid, Header, bound, certificate, Prod.mk.injEq, true_and]
  tauto

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-! ### Polynomial running time -/

private theorem polySlot : IsPolyTime fun s => checkSlot (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hj := A.comp F
  have hs := A.comp A
  have same := polyNatEq (hj.comp F) F
  exact combine Bool.and
    (polyCheckTally (f := inSlot fun _ => encodeNat 1)
      (polyIte same (polyConst (encodeNat 1)) (polyConst [])) (hj.comp F)
      (F.comp A) (polyConst (encodeNat 3)) (hs.comp F))
    (polyCheckTally (f := inSlot afterFrame)
      (polyIte same (hj.comp A) (polyConst [])) (hj.comp F)
      (F.comp A) (F.comp F) (hs.comp A))

private theorem polyRow : IsPolyTime fun s => checkRow (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have row := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyNatLt (polyConst []) (j.comp polyFirstFrame))
    (combine Bool.and (polyFrameCountEq (polyConst (encodeNat 1)) row)
      (combine Bool.and (polyNatEq (j.comp polyAfterFrame) (row.comp polyFirstFrame))
        (polyNotB (polyNatLt polyFirstFrame (j.comp polyAfterFrame)))))

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x₁ := hx.comp A
  have x₂ := x₁.comp A
  have x₃ := x₂.comp A
  have b := (x₂.comp F).comp F
  have js := hw.comp F
  have hheader := combine Bool.and (polyNatEq (hx.comp F) (polyConst (encodeNat 3)))
    (combine Bool.and (polyNatEq (x₁.comp F) (polyConst (encodeNat 1)))
      (combine Bool.and (polyFrameCountEq (polyConst (encodeNat 1)) (x₂.comp F))
        (combine Bool.and (polyNatLt (polyConst []) b) (polyNatLt (polyConst []) (x₃.comp A)))))
  exact combine Bool.and hheader (combine Bool.and (polyAll2 polyRow b js (x₃.comp F))
    (combine Bool.and (polyCheckTally (f := fun _ => firstFrame) ((A.comp F).comp F)
      (polyConst []) js (x₃.comp A) ((hw.comp A).comp F))
      (polyAll2 polySlot (polyPack b js) js ((hw.comp A).comp A))))

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have ns := polyDecodable_list n
  have t := polyDecodable_prod n ns
  have inst : PolyDecodable Inst := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod ns (polyDecodable_prod (polyDecodable_list ns) n)))
  have cert : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n))
    (polyDecodable_prod t (polyDecodable_list (polyDecodable_prod t t)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (polyRaw x w)) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Length of the witness -/

private theorem list_size {α : Type} [BitstringEncoding α] {l : List α} {n k : ℕ}
    (hl : l.length ≤ n) (hk : ∀ a ∈ l, (bitEncode a).length ≤ k) :
    (bitEncode l).length ≤ n * (2 * k + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * k + 1) hl)
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have := ih fun x hx => hk x (List.mem_cons_of_mem a hx)
    have := hk a (List.mem_cons_self ..)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem tally_size {J : List Job} {n : ℕ} (hl : J.length ≤ n) (f : Job → ℕ)
    (ht : (J.map f).sum.size ≤ n) :
    (bitEncode (tally J f)).length ≤ 2 * n + 1 + n * (2 * n + 1) := by
  have h := list_nat_encode_length_le (J.map f) n fun _ ha =>
    (Nat.size_le_size (List.le_sum_of_mem ha)).trans ht
  change (delimit (bitEncode (J.map f).sum) ++ bitEncode (J.map f)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  rw [List.length_map] at h
  exact Nat.add_le_add (by omega) (h.trans (Nat.mul_le_mul_right _ hl))

private theorem input_sizes {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.2.2.2.1.length ≤ x.length ∧ (bound i 0).size ≤ x.length + 1 ∧
      i.2.2.2.2.size ≤ x.length + 1 := by
  have size (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  obtain ⟨_, hx₁⟩ := decode_pair_fields hx
  obtain ⟨_, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hb, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hr, hk⟩ := decode_pair_fields hx₃
  have hK : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = i.2.2.2.2 :=
    Option.some.inj hk
  have := length_frames x
  have := length_frames (afterFrame x)
  have := length_frames (afterFrame (afterFrame x))
  have := length_frames (afterFrame (afterFrame (afterFrame x)))
  have := length_frames (firstFrame (afterFrame (afterFrame x)))
  refine ⟨(decoded_list_length_le hr).trans (by omega), ?_, ?_⟩
  · rw [bound, ← first_nat hb]
    exact (size _).trans (by omega)
  · rw [← hK]
    exact (size _).trans (by omega)

private theorem certificate_size {x : Bits} {i : Inst} {J : List Job}
    (hx : bitDecode x = some i) (h : Valid i J) :
    (bitEncode (certificate J)).length ≤ 72 * (x.length + 3) ^ 3 := by
  let n := x.length + 3
  obtain ⟨hr, hb, hk⟩ := input_sizes hx
  obtain ⟨_, ha, ht, hf⟩ := h
  have hl : J.length ≤ n := by rw [ha.length_eq]; omega
  have htotal := tally_size hl Prod.fst ((Nat.size_le_size ht).trans (by omega))
  have hJ : (bitEncode J).length ≤ n * (2 * (3 * n + 1) + 1) := by
    refine list_size hl fun j hj => ?_
    have h₁ := (List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hj)).trans ht
    have h₂ : j.2 ≤ bound i 0 := by
      obtain ⟨t, hjt, rfl⟩ := List.getElem_of_mem hj
      exact (ha.get hjt (ha.length_eq ▸ hjt)).2.2.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size h₁
    have := Nat.size_le_size h₂
    omega
  let d := 2 * n + 1 + n * (2 * n + 1)
  have hS : (bitEncode (J.map (usage J))).length ≤ n * (2 * (3 * d + 1) + 1) := by
    refine list_size (by simpa using hl) (List.forall_mem_map.mpr fun j hj => ?_)
    obtain ⟨hp, hq⟩ := hf j hj
    have h₁ : (bitEncode (usage J j).1).length ≤ d :=
      tally_size hl (atTime j.1 fun _ => 1) ((Nat.size_le_size hp).trans (by
        have : Nat.size 3 = 2 := by decide
        omega))
    have h₂ : (bitEncode (usage J j).2).length ≤ d :=
      tally_size hl (atTime j.1 Prod.snd) ((Nat.size_le_size hq).trans (by omega))
    change (delimit (bitEncode (usage J j).1) ++ bitEncode (usage J j).2).length ≤ _
    rw [List.length_append, length_delimit]
    omega
  change (delimit (bitEncode J) ++ (delimit (bitEncode (tally J Prod.fst)) ++
    bitEncode (J.map (usage J)))).length ≤ 72 * n ^ 3
  simp only [List.length_append, length_delimit]
  have h₁ : 1 ≤ n := by omega
  have h₂ := Nat.le_mul_of_pos_right n h₁
  have h₃ := Nat.le_mul_of_pos_right (n * n) h₁
  dsimp only [d] at hS
  nlinarith

/-- **RESOURCE CONSTRAINED SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP for one
resource and three processors.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem threeProcessorOneResourceTotalCompletionTime_mem_NP :
    threeProcessorOneResourceTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 72 * (Polynomial.X + Polynomial.C 3) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [threeProcessorOneResourceTotalCompletionTimeDec, verify, hx]
  | some i =>
    simp only [threeProcessorOneResourceTotalCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hp, hr, ht⟩
      have h := complete hw hp hr ht
      refine ⟨bitEncode (certificate (jobs i σ)), by simpa using certificate_size hx h, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).2 ⟨h, rfl⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some C =>
        simp only [verify, Bool.and_eq_true] at hv
        exact sound ((checkRaw_iff hx hw).1 hv.2).1

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceTotalCompletionTime
