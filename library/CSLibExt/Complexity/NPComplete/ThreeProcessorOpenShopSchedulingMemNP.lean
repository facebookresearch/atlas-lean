/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorOpenShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-processor open-shop scheduling belongs to NP

A certificate lists, in input order, a strictly increasing job tag and three pairs of start
and finish times per job. The tags distinguish even identical jobs when comparing all pairs
of rows. A two-term SUBSET-SUM check validates each finish time. Within a job we check
half-open intervals (including empty ones); on a processor we require distinct starts even
for tasks of duration zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling

open BitstringEncoding Computability ComplexityTheory
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open OpenShopScheduling (OpenShopSchedulingInstance OpenShopSchedulingFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Slot := ℕ × ℕ
private abbrev Row := ℕ × List Slot
private abbrev Bits := List Bool

private def slot (r : Row) (p : Fin 3) := r.2.getD p.val (0, 0)

private def Fits (d : ℕ) (job : List ℕ) (r : Row) : Prop :=
  job.length = 3 ∧ r.2.length = 3 ∧
  (∀ p : Fin 3, (slot r p).1 + job.getD p.val 0 = (slot r p).2 ∧ (slot r p).2 ≤ d) ∧
  ∀ p q : Fin 3, p ≠ q → Disjoint (Set.Ico (slot r p).1 (slot r p).2)
    (Set.Ico (slot r q).1 (slot r q).2)

private def Compatible (a b : Row) : Prop :=
  a.1 ≠ b.1 → ∀ p : Fin 3, (slot a p).1 ≠ (slot b p).1 ∧
    ((slot a p).1 < (slot b p).1 → (slot a p).2 ≤ (slot b p).1)

private def Valid (jobs : List (List ℕ)) (d : ℕ) (rs : List Row) : Prop :=
  0 < d ∧ List.Forall₂ (Fits d) jobs rs ∧ rs.Pairwise (fun a b => a.1 < b.1) ∧
    ∀ a ∈ rs, ∀ b ∈ rs, Compatible a b

private def record (jobs : List (List ℕ)) (d : ℕ) (σ : Fin 3 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) : Row :=
  (j.val, List.ofFn fun p => (σ p j, σ p j + taskLength (3, jobs, d) p j))

private theorem slot_record (jobs : List (List ℕ)) (d : ℕ) (σ : Fin 3 → Fin jobs.length → ℕ)
    (j : Fin jobs.length) (p : Fin 3) :
    slot (record jobs d σ j) p = (σ p j, σ p j + taskLength (3, jobs, d) p j) := by
  unfold slot record
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {jobs : List (List ℕ)} {d : ℕ} {σ : Fin 3 → Fin jobs.length → ℕ}
    (hw : WellFormed (3, jobs, d)) (hs : IsOpenShopSchedule (3, jobs, d) σ) :
    Valid jobs d (List.ofFn (record jobs d σ)) := by
  refine ⟨hw.1.2.2, List.forall₂_iff_get.mpr ⟨by simp, ?_⟩,
    List.pairwise_ofFn.mpr (fun _ _ h => h), ?_⟩
  · intro i hi hi'
    rw [List.get_ofFn]
    let j : Fin jobs.length := ⟨i, hi⟩
    refine ⟨hw.1.2.1 _ (List.get_mem ..), by simp [record], ?_, ?_⟩
    · intro p
      rw [slot_record]
      exact ⟨rfl, hs.2.2.2 p j⟩
    · intro p q hpq
      rw [slot_record, slot_record]
      exact hs.2.2.1 j p q hpq
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    intro h p
    rw [slot_record, slot_record]
    exact ⟨fun he => h (congrArg Fin.val (hs.1 p he)), hs.2.1 p k j⟩

private theorem sound {jobs : List (List ℕ)} {d : ℕ} {rs : List Row} (hv : Valid jobs d rs) :
    WellFormed (3, jobs, d) ∧ OpenShopSchedulingFeasible (3, jobs, d) := by
  obtain ⟨hd, hf, ht, hc⟩ := hv
  let row := fun j : Fin jobs.length => rs.get (j.cast hf.length_eq)
  have fits (j : Fin jobs.length) : Fits d (jobs.get j) (row j) := hf.get j.isLt _
  have pair (j k : Fin jobs.length) (hne : j ≠ k) : (row j).1 ≠ (row k).1 := by
    have inc (u v : Fin jobs.length) (h : u < v) : (row u).1 < (row v).1 :=
      List.pairwise_iff_get.mp ht (u.cast hf.length_eq) (v.cast hf.length_eq) h
    rcases lt_or_gt_of_ne hne with h | h
    · exact (inc _ _ h).ne
    · exact (inc _ _ h).ne'
  have mach (j k : Fin jobs.length) (hne : j ≠ k) :=
    hc (row j) (List.get_mem ..) (row k) (List.get_mem ..) (pair j k hne)
  let σ := fun (p : Fin 3) (j : Fin jobs.length) => (slot (row j) p).1
  have finish (p : Fin 3) (j : Fin jobs.length) :
      σ p j + taskLength (3, jobs, d) p j = (slot (row j) p).2 := (fits j).2.2.1 p |>.1
  refine ⟨⟨⟨Nat.zero_lt_succ 2, ?_, hd⟩, rfl⟩, σ, ?_, ?_, ?_, ?_⟩
  · intro job h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
    exact (fits j).1
  · intro p j k h
    exact by_contra fun hne => (mach j k hne p).1 h
  · intro p j k h
    rw [finish]
    exact (mach k j (fun e => h.ne (congrArg (σ p) e)) p).2 h
  · intro j p q h
    rw [finish, finish]
    exact (fits j).2.2.2 p q h
  · intro p j
    rw [finish]
    exact ((fits j).2.2.1 p).2

/-! ## Checking the actual bit strings -/

private def every (f : Fin 3 → Bool) : Bool := (List.finRange 3).all f

private theorem every_iff (f : Fin 3 → Bool) : every f = true ↔ ∀ p, f p = true := by
  simp only [every, List.all_eq_true, List.mem_finRange, forall_true_left]

private def rawSlot (r : Bits) (p : Fin 3) : Bits := frameAt (encodeNat p.val) (afterFrame r)

private def firstNat (s : Bits) := decodeNat (firstFrame s)
private def finish (s : Bits) := decodeNat (afterFrame s)

private def onTime (d job r : Bits) (p : Fin 3) : Bool :=
  let s := rawSlot r p
  decide (firstNat s + decodeNat (frameAt (encodeNat p.val) job) = finish s) &&
    !decide (decodeNat d < finish s)

private def apart (s t : Bits) : Bool :=
  !decide (firstNat s < finish s) || !decide (firstNat t < finish t) ||
    !decide (firstNat t < finish s) || !decide (firstNat s < finish t)

private def rowCheck (d job r : Bits) : Bool :=
  frameCountEq (encodeNat 3) job && frameCountEq (encodeNat 3) (afterFrame r) &&
    every (onTime d job r) && every fun p => every fun q =>
      decide (p = q) || apart (rawSlot r p) (rawSlot r q)

private def machine (s t : Bits) : Bool :=
  !decide (firstNat s = firstNat t) &&
    (!decide (firstNat s < firstNat t) || !decide (firstNat t < finish s))

private def pairCheck (a b : Bits) : Bool :=
  frameCountEq (encodeNat 3) (afterFrame a) && frameCountEq (encodeNat 3) (afterFrame b) &&
    (decide (firstNat a = firstNat b) || every fun p => machine (rawSlot a p) (rawSlot b p))

-- Empty rows are sentinels, never real jobs. Compare consecutive tags by a shifted zip.
private def nextTag (_ a b : Bits) : Bool :=
  frameCountEq [] (afterFrame a) || frameCountEq [] (afterFrame b) ||
    decide (firstNat a < firstNat b)

private def sentinel : Row := (0, [])

private def tags (w : Bits) : Bool :=
  all2 nextTag [] (delimit (bitEncode sentinel) ++ w) (w ++ bitEncode [sentinel])

private def check (x w : Bits) : Bool :=
  let d := afterFrame (afterFrame x)
  decide (firstNat x = decodeNat (encodeNat 3)) && decide (decodeNat [] < decodeNat d) &&
    all2 rowCheck d (firstFrame (afterFrame x)) w && tags w &&
    allF (fun rows a => allF pairCheck a rows) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := OpenShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && check q.1 q.2

private theorem fields {b : Bits} {n : ℕ} {α : Type} [BitstringEncoding α] {a : α}
    (h : bitDecode b = some (n, a)) : firstNat b = n ∧ bitDecode (afterFrame b) = some a :=
  ⟨Option.some.inj (decode_pair_fields h).1, (decode_pair_fields h).2⟩

private theorem at_three {α : Type} [BitstringEncoding α] {bs : Bits} {xs : List α}
    (h : bitDecode bs = some xs) (hl : xs.length = 3) (p : Fin 3) (z : α) :
    bitDecode (frameAt (encodeNat p.val) bs) = some (xs.getD p.val z) := by
  have hp : p.val < xs.length := hl.symm ▸ p.isLt
  have he := frameAt_decode h (j := encodeNat p.val) (by rw [decode_encodeNat]; exact hp)
  simpa only [decode_encodeNat, List.getD_eq_getElem _ _ hp] using he

private theorem times {b : Bits} {r : Row} (h : bitDecode b = some r) (hl : r.2.length = 3)
    (p : Fin 3) : firstNat (rawSlot b p) = (slot r p).1 ∧ finish (rawSlot b p) = (slot r p).2 := by
  have hs : bitDecode (rawSlot b p) = some (slot r p) :=
    at_three (fields h).2 hl p (0, 0)
  exact ⟨(fields hs).1, Option.some.inj (fields hs).2⟩

private theorem rowCheck_iff {d job r : Bits} {D : ℕ} {js : List ℕ} {a : Row}
    (hd : bitDecode d = some D) (hj : bitDecode job = some js) (hr : bitDecode r = some a) :
    rowCheck d job r = true ↔ Fits D js a := by
  have hd' : decodeNat d = D := Option.some.inj hd
  simp only [rowCheck, frameCountEq_decode hj, frameCountEq_decode (fields hr).2,
    decode_encodeNat, Bool.and_eq_true, every_iff, Fits, and_assoc, decide_eq_true_eq]
  refine and_congr_right fun hjl => and_congr_right fun hrl => and_congr ?_ ?_
  · refine forall_congr' fun p => ?_
    have hn : decodeNat (frameAt (encodeNat p.val) job) = js.getD p.val 0 :=
      Option.some.inj (at_three hj hjl p 0)
    simp only [onTime, (times hr hrl p).1, (times hr hrl p).2, hd', hn,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  · refine forall_congr' fun p => forall_congr' fun q => ?_
    simp only [apart, (times hr hrl p).1, (times hr hrl p).2, (times hr hrl q).1,
      (times hr hrl q).2, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Set.Ico_disjoint_Ico]
    by_cases h : p = q <;> simp [h]
    omega

private theorem pairCheck_iff {x y : Bits} {a b : Row} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) :
    pairCheck x y = true ↔ a.2.length = 3 ∧ b.2.length = 3 ∧ Compatible a b := by
  simp only [pairCheck, frameCountEq_decode (fields hx).2, frameCountEq_decode (fields hy).2,
    decode_encodeNat, Bool.and_eq_true, and_assoc, Bool.or_eq_true, (fields hx).1,
    (fields hy).1, decide_eq_true_eq, every_iff, Compatible]
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  by_cases h : a.1 = b.1
  · simp [h]
  simp only [h, false_or, ne_eq, not_false_eq_true, true_implies]
  refine forall_congr' fun p => ?_
  simp only [machine, (times hx ha p).1, (times hx ha p).2, (times hy hb p).1,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  omega

private theorem zip_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → Bits → Bits → Bool} {c x y : Bits} {xs : List α} {ys : List β}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) (R : α → β → Prop)
    (hf : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (f c u v = true ↔ R a b)) :
    all2 f c x y = true ↔ List.Forall₂ R xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun u v a b hu hv =>
    Bool.eq_iff_iff.mpr ((hf u v a b hu hv).trans decide_eq_true_iff.symm)), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, List.all_eq_true, Prod.forall, decide_eq_true_eq]

private theorem all_iff {f : Bits → Bits → Bool} {c x : Bits} {rs : List Row}
    (hx : bitDecode x = some rs) (P : Row → Prop)
    (hf : ∀ u a, bitDecode u = some a → (f c u = true ↔ P a)) :
    allF f c x = true ↔ ∀ a ∈ rs, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) hx (fun u a hu =>
    Bool.eq_iff_iff.mpr ((hf u a hu).trans decide_eq_true_iff.symm))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem append_sentinel {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    bitDecode (w ++ bitEncode [sentinel]) = some (rs ++ [sentinel]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have he : w ++ bitEncode [sentinel] = ((bs ++ [bitEncode sentinel]).map delimit).flatten := by
    rw [blocks_decode_sound hb, List.map_append, List.flatten_append]
    rfl
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp

private def Adjacent (a b : Row) : Prop := a.2.length = 0 ∨ b.2.length = 0 ∨ a.1 < b.1

private theorem tags_iff {w : Bits} {rs : List Row} (hw : bitDecode w = some rs)
    (hl : ∀ a ∈ rs, a.2.length = 3) : tags w = true ↔ rs.Pairwise (fun a b => a.1 < b.1) := by
  have hpre : bitDecode (delimit (bitEncode sentinel) ++ w) = some (sentinel :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]; rfl
  unfold tags
  rw [zip_iff hpre (append_sentinel hw) Adjacent (fun x y a b hx hy => by
    simp only [nextTag, frameCountEq_decode (fields hx).2, frameCountEq_decode (fields hy).2,
      (fields hx).1, (fields hy).1, Bool.or_eq_true, decide_eq_true_eq, or_assoc, Adjacent]
    rfl), ← List.isChain_cons_append_singleton_iff_forall₂]
  have hleft (a : Row) : Adjacent sentinel a := Or.inl rfl
  have hright (a : Row) : Adjacent a sentinel := Or.inr (Or.inl rfl)
  let _ : Trans (fun a b : Row => a.1 < b.1) (fun a b : Row => a.1 < b.1)
      (fun a b : Row => a.1 < b.1) := ⟨lt_trans⟩
  rw [List.isChain_append, List.isChain_cons, ← List.isChain_iff_pairwise]
  simp only [hleft, implies_true, true_and, List.isChain_singleton, List.head?_cons,
    Option.mem_def, Option.some.injEq, forall_eq', hright, and_true]
  constructor
  · exact fun h => h.imp_of_mem_imp fun a b ha hb hab => by
      simpa [Adjacent, hl a ha, hl b hb] using hab
  · exact fun h => h.imp fun _ _ hlt => Or.inr (Or.inr hlt)

private theorem check_iff {x w : Bits} {m d : ℕ} {jobs : List (List ℕ)} {rs : List Row}
    (hx : bitDecode x = some (m, jobs, d)) (hw : bitDecode w = some rs) :
    check x w = true ↔ m = 3 ∧ Valid jobs d rs := by
  obtain ⟨hm, hr⟩ := fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hr
  have hd' : decodeNat (afterFrame (afterFrame x)) = d := Option.some.inj hd
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, hm, hd', decode_encodeNat,
    show decodeNat [] = 0 from rfl, and_assoc, Valid]
  rw [zip_iff hj hw (Fits d) (fun _ _ _ _ hu hv => rowCheck_iff hd hu hv)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hf => ?_
  have hl (a : Row) (ha : a ∈ rs) : a.2.length = 3 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (hf.get (i := j.val) (by rw [hf.length_eq]; exact j.isLt) j.isLt).2.1
  rw [tags_iff hw hl, all_iff hw (fun a => ∀ b ∈ rs,
    a.2.length = 3 ∧ b.2.length = 3 ∧ Compatible a b) (fun _ _ ha =>
      all_iff hw _ fun _ _ hb => pairCheck_iff ha hb)]
  exact and_congr_right fun _ => forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun b => forall_congr' fun hb => by simp only [hl a ha, hl b hb, true_and]

/-! ## Polynomial running time -/

private theorem polyEvery {f : Bits → Fin 3 → Bool} (h : ∀ p, IsPolyTime fun x => f x p) :
    IsPolyTime fun x => every (f x) := by
  unfold every
  induction List.finRange 3 with
  | nil => exact (polyConst []).comp polyIsEmpty
  | cons p ps ih => simp only [List.all_cons]; exact combine Bool.and (h p) ih

private theorem polySlot {r : Bits → Bits} (hr : IsPolyTime r) (p : Fin 3) :
    IsPolyTime fun x => rawSlot (r x) p :=
  polyFrameAt (polyConst (encodeNat p.val)) (hr.comp polyAfterFrame)

-- Select both summands. Normalization is essential: the input need not be canonical.
private theorem polyOnTime {d job r : Bits → Bits} (hd : IsPolyTime d) (hj : IsPolyTime job)
    (hr : IsPolyTime r) (p : Fin 3) : IsPolyTime fun x => onTime (d x) (job x) (r x) p := by
  have hs := polySlot hr p
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have ha := (hs.comp polyFirstFrame).comp hn
  have hb := (polyFrameAt (polyConst (encodeNat p.val)) hj).comp hn
  have hc := hs.comp polyAfterFrame
  have input := polyPack (hc.comp hn) (polyPack ha (hb.comp StreamScan.polyDelimit))
  have hsum := (StreamScan.polyPair input (polyConst [true, true])).comp isPolyTime_ssCheck
  have h := combine Bool.and hsum (polyNotB (polyNatLt hd hc))
  convert h using 1
  funext x
  simp only [onTime, Function.comp_apply, normalizeNat_eq_encode_decode]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  have he := SSVerify.ssCheck_encode [firstNat (rawSlot (r x) p),
    decodeNat (frameAt (encodeNat p.val) (job x))] (finish (rawSlot (r x) p)) [true, true]
  simpa [SSVerify.pick, encodeSS, firstNat, finish] using he.symm

private theorem polyApart {s t : Bits → Bits} (hs : IsPolyTime s) (ht : IsPolyTime t) :
    IsPolyTime fun x => apart (s x) (t x) := by
  have a := hs.comp polyFirstFrame
  have b := hs.comp polyAfterFrame
  have c := ht.comp polyFirstFrame
  have d := ht.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyNatLt a b))
    (polyNotB (polyNatLt c d))) (polyNotB (polyNatLt c b))) (polyNotB (polyNatLt a d))

private theorem polyRow : IsPolyTime fun x => rowCheck (firstFrame x) (firstFrame (afterFrame x))
    (afterFrame (afterFrame x)) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have h3 := polyConst (encodeNat 3)
  have hshape := combine Bool.and (polyFrameCountEq h3 hj)
    (polyFrameCountEq h3 (hr.comp polyAfterFrame))
  refine combine Bool.and (combine Bool.and hshape (polyEvery (polyOnTime polyFirstFrame hj hr)))
    (polyEvery fun p => polyEvery fun q => combine Bool.or ?_ (polyApart (polySlot hr p)
      (polySlot hr q)))
  by_cases he : p = q
  · simp only [he, decide_true]; exact (polyConst []).comp polyIsEmpty
  · simp only [decide_eq_false he]; exact (polyConst [true]).comp polyIsEmpty

private theorem polyPairCheck : IsPolyTime fun x => pairCheck (firstFrame x) (afterFrame x) := by
  have h3 := polyConst (encodeNat 3)
  have a := polyFirstFrame
  have b := polyAfterFrame
  refine combine Bool.and (combine Bool.and (polyFrameCountEq h3 (a.comp b))
    (polyFrameCountEq h3 (b.comp b))) (combine Bool.or (polyNatEq (a.comp a) (b.comp a))
      (polyEvery fun p => ?_))
  have u := polySlot a p
  have v := polySlot b p
  exact combine Bool.and (polyNotB (polyNatEq (u.comp a) (v.comp a)))
    (combine Bool.or (polyNotB (polyNatLt (u.comp a) (v.comp a)))
      (polyNotB (polyNatLt (v.comp a) (u.comp b))))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have nil := polyConst []
  have a := g.comp f
  have b := g.comp g
  have hn : IsPolyTime fun s => nextTag (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := combine Bool.or (combine Bool.or
    (polyFrameCountEq nil (a.comp g)) (polyFrameCountEq nil (b.comp g)))
    (polyNatLt (a.comp f) (b.comp f))
  have ht := polyAll2 (P := nextTag) hn nil (polyPack (polyConst (bitEncode sentinel)) hw)
    (StreamScan.polyAppend hw (polyConst (bitEncode [sentinel])))
  have hp := polyAllF (P := fun rows u => allF pairCheck u rows)
    (polyAllF (P := pairCheck) polyPairCheck g f) hw hw
  have hd := hx.comp b
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hx.comp f) (polyConst (encodeNat 3))) (polyNatLt nil hd))
    (polyAll2 (P := rowCheck) polyRow hd (hx.comp a) hw)) ht) hp

private theorem polyVerify : IsPolyTime verify := by
  have hraw : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hraw
  have hw := polyAfterFrame.comp hraw
  have n := polyDecodable_nat
  have i := polyDecodable_prod n (polyDecodable_prod (polyDecodable_list (polyDecodable_list n)) n)
  have r := polyDecodable_list (polyDecodable_prod n (polyDecodable_list (polyDecodable_prod n n)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (i _ hx) (r _ hw)) (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    verify]

/-! ## Polynomial certificate size -/

private theorem encode_table_le {α : Type} [BitstringEncoding α] {n : ℕ}
    (f : Fin n → α) (m : ℕ) (h : ∀ j, (bitEncode (f j)).length ≤ m) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * m + 1) := by
  induction n with
  | zero => simp only [List.ofFn_zero, Nat.zero_mul]; exact Nat.le_refl 0
  | succ n ih =>
    rw [List.ofFn_succ, Nat.succ_mul, Nat.add_comm (n * (2 * m + 1))]
    change (delimit (bitEncode (f 0)) ++ bitEncode (List.ofFn fun j => f j.succ)).length ≤ _
    rw [List.length_append, length_delimit]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h 0)) _)
      (ih _ fun j => h j.succ)

private theorem short {x : Bits} {jobs : List (List ℕ)} {d : ℕ}
    {σ : Fin 3 → Fin jobs.length → ℕ} (hx : bitDecode x = some (3, jobs, d))
    (hs : IsOpenShopSchedule (3, jobs, d) σ) :
    (bitEncode (List.ofFn (record jobs d σ))).length ≤ x.length * (40 * x.length + 57) := by
  have hj := decoded_middle_list_length_le hx
  have hd : d.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame (afterFrame x)) = d :=
      Option.some.inj (decode_pair_fields (fields hx).2).2
    rw [← he, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.succ_le_succ
      ((length_afterFrame_le _).trans (length_afterFrame_le x)))
  refine (encode_table_le (record jobs d σ) (20 * x.length + 28) (fun j => ?_)).trans ?_
  · have htag : j.val.size ≤ x.length := Nat.size_le.mpr
      (lt_trans (j.isLt.trans_le hj) Nat.lt_two_pow_self)
    let times := fun p : Fin 3 => (σ p j, σ p j + taskLength (3, jobs, d) p j)
    have ht : ∀ p, (bitEncode (times p)).length ≤ 3 * (x.length + 1) + 1 := by
      intro p
      have he := (Nat.size_le_size (hs.2.2.2 p j)).trans hd
      have hb := (Nat.size_le_size (Nat.le_add_right (σ p j)
        (taskLength (3, jobs, d) p j))).trans he
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only [times]
      omega
    have hrow := encode_table_le times _ ht
    change (delimit (bitEncode j.val) ++ bitEncode (List.ofFn times)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  · exact Nat.mul_le_mul hj (by omega)

/-- **THREE-PROCESSOR OPEN-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeProcessorOpenShopScheduling_mem_NP :
    threeProcessorOpenShopSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 40 * Polynomial.X + Polynomial.C 57),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := OpenShopSchedulingInstance) x with
  | none => simp [threeProcessorOpenShopSchedulingDec, verify, hx]
  | some i =>
    obtain ⟨m, jobs, d⟩ := i
    simp only [threeProcessorOpenShopSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs⟩
      obtain rfl : m = 3 := hw.2
      refine ⟨bitEncode (List.ofFn (record jobs d σ)), by simpa using short hx hs, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode _)).mpr ⟨rfl, complete hw hs⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at h
      | some rs =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at h
        obtain ⟨rfl, hv⟩ := (check_iff hx hw).mp h
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOpenShopScheduling
