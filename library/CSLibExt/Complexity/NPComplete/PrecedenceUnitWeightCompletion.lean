/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Subperm

/-!
# Unit-weight completion time with precedence constraints belongs to NP

A certificate lists the jobs in execution order, giving the completion time and running sum
of completion times after each job. Adjacent entries need only two binary addition tests.
Positive processing times make the completion times strictly increasing, so a scan over all
pairs of entries can detect both repeated indices and backward precedence edges. Both counters
fit under the given bound on the sum. The checks below read the input as supplied, without
assuming that decoded natural numbers were canonically encoded.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PrecedenceWeightedCompletion (WeightedCompletionStep)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Instance := PrecedenceUnitWeightCompletionInstance
private abbrev Entry := ℕ × ℕ × ℕ

-- Each entry records (job, finishing time, cumulative cost).
private def Run (i : Instance) : ℕ × ℕ → List Entry → Prop
  | _, [] => True
  | s, e :: es => e.1 < i.1.length ∧ s.1 + (i.1.getD e.1 (0, 0)).1 = e.2.1 ∧
      s.2 + e.2.1 = e.2.2 ∧ e.2.2 ≤ i.2.2 ∧ Run i e.2 es

private def Forward (i : Instance) (j k : ℕ) : Prop := j ≠ k ∧ (k, j) ∉ i.2.1

private def Compatible (i : Instance) (a b : Entry) : Prop :=
  a.2.1 < b.2.1 → Forward i a.1 b.1

private def Pass (i : Instance) (es : List Entry) : Prop :=
  WellFormed i ∧ es.length = i.1.length ∧ Run i (0, 0) es ∧
    ∀ a ∈ es, ∀ b ∈ es, Compatible i a b

private theorem job_spec {i : Instance} (hw : WellFormed i) {j : ℕ} (hj : j < i.1.length) :
    0 < (i.1.getD j (0, 0)).1 ∧ (i.1.getD j (0, 0)).2 = 1 := by
  rw [List.getD_eq_getElem _ _ hj]
  exact hw.2.1 _ (List.getElem_mem hj)

private theorem run_spec {i : Instance} (hw : WellFormed i) {s : ℕ × ℕ} {es : List Entry}
    (hr : Run i s es) (hs : s.2 ≤ i.2.2) :
    ((es.map Prod.fst).foldl (WeightedCompletionStep i.1) s).2 ≤ i.2.2 ∧
    (∀ e ∈ es, e.1 < i.1.length ∧ s.1 < e.2.1 ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ i.2.2) ∧
    es.Pairwise (fun a b => a.2.1 < b.2.1) := by
  induction es generalizing s with
  | nil => simp [hs]
  | cons e es ih =>
    obtain ⟨hj, ht, hc, hk, hr⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hr)
    obtain ⟨hp, hw1⟩ := job_spec hw hj
    obtain ⟨hcost, hmem, hpw⟩ := ih hr hk
    have hstep : WeightedCompletionStep i.1 s e.1 = e.2 := by
      simp only [WeightedCompletionStep, hw1, ht, one_mul, hc]
    refine ⟨by simpa only [List.map_cons, List.foldl_cons, hstep] using hcost, ?_,
      List.pairwise_cons.mpr ⟨fun b hb => (hmem b hb).2.1, hpw⟩⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hj, by omega, by omega, hk⟩
    · obtain ⟨hbj, hbt, hbc⟩ := hmem b hb
      exact ⟨hbj, by omega, hbc⟩

private theorem make_run {i : Instance} (hw : WellFormed i) (js : List ℕ) (s : ℕ × ℕ)
    (hj : ∀ j ∈ js, j < i.1.length)
    (hk : (js.foldl (WeightedCompletionStep i.1) s).2 ≤ i.2.2) :
    ∃ es : List Entry, es.map Prod.fst = js ∧ Run i s es := by
  induction js generalizing s with
  | nil => exact ⟨[], rfl, by simp [Run]⟩
  | cons j js ih =>
    have hj' := hj j (by simp)
    let t := s.1 + (i.1.getD j (0, 0)).1
    have hstep : WeightedCompletionStep i.1 s j = (t, s.2 + t) := by
      simp only [WeightedCompletionStep, (job_spec hw hj').2, one_mul, t]
    rw [List.foldl_cons, hstep] at hk
    obtain ⟨es, he, hr⟩ := ih (t, s.2 + t) (fun k h => hj k (by simp [h])) hk
    have hmono (l : List ℕ) (u : ℕ × ℕ) :
        u.2 ≤ (l.foldl (WeightedCompletionStep i.1) u).2 := by
      induction l generalizing u with
      | nil => exact le_rfl
      | cons a l ih' =>
        exact (Nat.le_add_right _ _).trans (ih' (WeightedCompletionStep i.1 u a))
    exact ⟨(j, t, s.2 + t) :: es, by simp [he], by
      rw [Run]
      exact ⟨hj', rfl, rfl, (hmono js (t, s.2 + t)).trans hk, hr⟩⟩

private theorem pass_sound {i : Instance} {es : List Entry} (h : Pass i es) :
    WellFormed i ∧ PrecedenceUnitWeightCompletionFeasible i := by
  obtain ⟨hw, hlen, hr, hc⟩ := h
  obtain ⟨hk, hm, ht⟩ := run_spec hw hr (Nat.zero_le _)
  let js := es.map Prod.fst
  have hp : js.Pairwise (Forward i) :=
    List.pairwise_map.mpr (ht.imp_of_mem fun ha hb => hc _ ha _ hb)
  have hn : js.Nodup := hp.imp fun h => h.1
  have hperm : js.Perm (List.range i.1.length) := by
    apply List.Subperm.perm_of_length_le (hn.subperm ?_) (by simp [js, hlen])
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (hm e he).1
  refine ⟨hw, js, hperm, ?_, hk⟩
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, hne⟩ := hw.1 _ hab
  have ma : a ∈ js := hperm.mem_iff.mpr (List.mem_range.mpr ha)
  have mb : b ∈ js := hperm.mem_iff.mpr (List.mem_range.mpr hb)
  refine lt_of_not_ge fun hge => ?_
  have hlt := lt_of_le_of_ne hge (fun he => hne ((List.idxOf_inj ma).mp he.symm))
  have hback := List.pairwise_iff_getElem.mp hp _ _ (List.idxOf_lt_length_iff.mpr mb)
    (List.idxOf_lt_length_iff.mpr ma) hlt
  rw [List.getElem_idxOf, List.getElem_idxOf] at hback
  exact hback.2 hab

private theorem pass_complete {i : Instance} (hw : WellFormed i)
    (hf : PrecedenceUnitWeightCompletionFeasible i) : ∃ es, Pass i es := by
  obtain ⟨js, hperm, hprec, hk⟩ := hf
  obtain ⟨es, he, hr⟩ := make_run hw js (0, 0)
    (fun _ h => List.mem_range.mp (hperm.mem_iff.mp h)) hk
  have hn := hperm.nodup_iff.mpr List.nodup_range
  have hp : js.Pairwise (Forward i) := by
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    have hne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hn) a b ha hb hab
    refine ⟨hne, fun h => ?_⟩
    have hlt : js.idxOf js[b] < js.idxOf js[a] := hprec _ h
    rw [hn.idxOf_getElem b hb, hn.idxOf_getElem a ha] at hlt
    exact (Nat.not_lt_of_ge hab.le) hlt
  rw [← he, List.pairwise_map] at hp
  have ht := (run_spec hw hr (Nat.zero_le _)).2.2
  have hl : es.length = i.1.length := by simpa [← he] using hperm.length_eq
  refine ⟨es, hw, hl, hr, fun a ha b hb => ?_⟩
  exact List.Pairwise.forall_of_forall_of_flip (R := Compatible i)
    (fun _ _ h => (lt_irrefl _ h).elim) (hp.imp (S := Compatible i) fun h _ => h)
    (ht.imp (S := flip (Compatible i)) fun h h' => (lt_asymm h h').elim) ha hb

/-! ### Checks on the original frames -/

private abbrev Bits := List Bool

private def bound (x : Bits) := afterFrame (afterFrame x)
private def edges (x : Bits) := firstFrame (afterFrame x)
private def firstNat (p : Bits) := decodeNat (firstFrame p)
private def finish (p : Bits) := decodeNat (firstFrame (afterFrame p))
private def cost (p : Bits) := decodeNat (afterFrame (afterFrame p))

private def jobOK (_ p : Bits) : Bool :=
  decide (0 < firstNat p) && decide (decodeNat (afterFrame p) = 1)

private def edgeOK (jobs p : Bits) : Bool :=
  frameLt (firstFrame p) jobs && frameLt (afterFrame p) jobs &&
    !decide (firstNat p = decodeNat (afterFrame p))

private def wfRaw (x : Bits) : Bool :=
  allF edgeOK (firstFrame x) (edges x) && allF jobOK [] (firstFrame x) &&
    decide (0 < decodeNat (bound x))

-- The empty frame at the left supplies zero counters. At the right it ends the scan.
private def advance (x p q : Bits) : Bool :=
  q.isEmpty || (frameLt (firstFrame q) (firstFrame x) &&
    decide (finish p + firstNat (frameAt (firstFrame q) (firstFrame x)) = finish q) &&
    decide (cost p + finish q = cost q) && !decide (decodeNat (bound x) < cost q))

private def noMatch (pair edge : Bits) : Bool :=
  !(decide (firstNat pair = firstNat edge) &&
    decide (decodeNat (afterFrame pair) = decodeNat (afterFrame edge)))

private def compareEntries (ctx q : Bits) : Bool :=
  let p := afterFrame ctx
  !decide (finish p < finish q) || (!decide (firstNat p = firstNat q) &&
    allF noMatch (delimit (firstFrame q) ++ firstFrame p) (firstFrame ctx))

private def compareRow (ctx p : Bits) : Bool :=
  allF compareEntries (delimit (firstFrame ctx) ++ p) (afterFrame ctx)

private def check (x w : Bits) : Bool :=
  wfRaw x && all2 (fun _ _ _ => true) [] w (firstFrame x) &&
    all2 advance x (delimit [] ++ w) (w ++ delimit []) &&
    allF compareRow (delimit (edges x) ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && check q.1 q.2

-- Transfer a universally quantified test without requiring a decision procedure for its
-- specification. This also covers noncanonical encodings of the entries.
private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {xs : List α}
    {f : Bits → Bits → Bool} {P : α → Prop} (hx : bitDecode x = some xs)
    (h : ∀ p a, bitDecode p = some a → (f c p = true ↔ P a)) :
    allF f c x = true ↔ ∀ a ∈ xs, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) hx fun p a hp =>
    Bool.eq_iff_iff.mpr (by simpa using h p a hp)]
  simp

private theorem pair_values {p : Bits} {a b : ℕ} (h : bitDecode p = some (a, b)) :
    firstNat p = a ∧ decodeNat (afterFrame p) = b := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨Option.some.inj ha, Option.some.inj hb⟩

private theorem entry_values {p : Bits} {e : Entry} (h : bitDecode p = some e) :
    firstNat p = e.1 ∧ finish p = e.2.1 ∧ cost p = e.2.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact ⟨Option.some.inj ha, pair_values hb⟩

private theorem wf_iff {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    wfRaw x = true ↔ WellFormed i := by
  obtain ⟨hj, hr⟩ := decode_pair_fields hx
  obtain ⟨hp, hk⟩ := decode_pair_fields hr
  have hk' : decodeNat (bound x) = i.2.2 := Option.some.inj hk
  simp only [wfRaw, Bool.and_eq_true, and_assoc, hk', decide_eq_true_eq, WellFormed,
    PrecedenceWeightedCompletion.WellFormed, edges]
  refine and_congr (all_iff hp ?_) (and_congr_left' ?_)
  · intro p a ha
    obtain ⟨he, he'⟩ := pair_values ha
    simp [edgeOK, frameLt_decode hj, ← show firstNat p = decodeNat (firstFrame p) from rfl,
      he, he', and_assoc]
  · refine all_iff hj ?_
    intro p a ha
    obtain ⟨he, he'⟩ := pair_values ha
    simp [jobOK, he, he']

private theorem row_iff {x w : Bits} {i : Instance} {es : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some es) :
    allF compareRow (delimit (edges x) ++ w) w = true ↔
      ∀ a ∈ es, ∀ b ∈ es, Compatible i a b := by
  have hp : bitDecode (edges x) = some i.2.1 := (decode_pair_fields (decode_pair_fields hx).2).1
  refine all_iff hw fun p a ha => ?_
  simp only [compareRow, firstFrame_delimit, afterFrame_delimit]
  refine all_iff hw fun q b hb => ?_
  obtain ⟨hpa, hta, -⟩ := entry_values ha
  obtain ⟨hqb, htb, -⟩ := entry_values hb
  have hscan : allF noMatch (delimit (firstFrame q) ++ firstFrame p) (edges x) = true ↔
      ∀ e ∈ i.2.1, (b.1, a.1) ≠ e := by
    refine all_iff hp ?_
    rintro r ⟨j, k⟩ hr
    obtain ⟨hrj, hrk⟩ := pair_values hr
    unfold firstNat at hpa hqb hrj
    simp [noMatch, firstNat, hrk, hpa, hqb, hrj, or_iff_not_imp_left]
  simp only [compareEntries, afterFrame_delimit, firstFrame_delimit, Bool.or_eq_true,
    Bool.and_eq_true, hscan, hpa, hqb, hta, htb, Compatible, Forward]
  rw [or_iff_not_imp_left]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
  exact imp_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h hm => h _ hm rfl, fun h e he heq => h (heq.symm ▸ he)⟩

private theorem advance_iff {x q : Bits} {i : Instance} {e : Entry}
    (hx : bitDecode x = some i) (hq : bitDecode q = some e) (p : Bits) :
    advance x p q = true ↔ e.1 < i.1.length ∧
      finish p + (i.1.getD e.1 (0, 0)).1 = e.2.1 ∧ cost p + e.2.1 = e.2.2 ∧ e.2.2 ≤ i.2.2 := by
  have hne : q ≠ [] := by
    rintro rfl
    change none = some e at hq
    contradiction
  have hn : q.isEmpty = false := by simpa using hne
  obtain ⟨hj, ht, hc⟩ := entry_values hq
  obtain ⟨hjobs, hr⟩ := decode_pair_fields hx
  have hk : decodeNat (bound x) = i.2.2 := Option.some.inj (decode_pair_fields hr).2
  unfold firstNat at hj
  simp only [advance, hn, Bool.false_or, frameLt_decode hjobs,
    Bool.and_eq_true, hj, ht, hc, hk, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, and_assoc]
  refine and_congr_right fun hlt => ?_
  have ha := frameAt_decode hjobs (j := firstFrame q) (hj.symm ▸ hlt)
  have he : firstNat (frameAt (firstFrame q) (firstFrame x)) = (i.1.getD e.1 (0, 0)).1 := by
    rw [← hj, List.getD_eq_getElem _ _ (show decodeNat (firstFrame q) < i.1.length by omega)]
    exact (pair_values ha).1
  rw [he]

private theorem run_iff {x w : Bits} {i : Instance} {es : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some es) :
    all2 advance x (delimit [] ++ w) (w ++ delimit []) = true ↔ Run i (0, 0) es := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some es at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hb, show delimit [] ++ (bs.map delimit).flatten =
    (([] :: bs).map delimit).flatten by simp, show (bs.map delimit).flatten ++ delimit [] =
    ((bs ++ [[]]).map delimit).flatten by simp, all2_frames]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    decide_true, Bool.true_and]
  suffices ∀ p : Bits, (((p :: bs).zip (bs ++ [[]])).all fun z => advance x z.1 z.2) = true ↔
      Run i (finish p, cost p) es from this []
  clear hw hb hm
  induction hf with
  | nil => simp [Run, advance]
  | @cons q e qs es hq _ ih =>
    intro p
    obtain ⟨-, ht, hc⟩ := entry_values hq
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      advance_iff hx hq, ih q, ht, hc, Run, and_assoc]

private theorem verify_iff {x w : Bits} {i : Instance} {es : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some es) :
    verify (x, w) = true ↔ Pass i es := by
  have hl := all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) (c := []) hw
    (decode_pair_fields hx).1 (fun _ _ _ _ _ _ => rfl)
  have ht : ((es.zip i.1).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check, Bool.and_eq_true,
    wf_iff hx, hl, ht, Bool.and_true, decide_eq_true_eq, run_iff hx hw, row_iff hx hw,
    Pass, and_assoc]

/-! ### Polynomial running time -/

private theorem poly_check {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have z := polyConst []
  have j := r.comp f
  have k := r.comp r
  have hjob : IsPolyTime fun s => jobOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt z j) (polyNatEq k (polyConst [true]))
  have hedge : IsPolyTime fun s => edgeOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt j f) (polyFrameLt k f))
      (polyNotB (polyNatEq j k))
  have hpre := (hx.comp r).comp f
  have hwf : IsPolyTime fun s => wfRaw (X s) :=
    combine Bool.and (combine Bool.and (polyAllF hedge (hx.comp f) hpre)
      (polyAllF hjob z (hx.comp f))) (polyNatLt z ((hx.comp r).comp r))
  -- In the zipped scan `j` reads the preceding entry and `k` the current one.
  have ht := (k.comp r).comp f
  have hc := (k.comp r).comp r
  have hp := (polyFrameAt (k.comp f) (f.comp f)).comp f
  have hstep : IsPolyTime fun s => advance (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (k.comp polyIsEmpty) (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt (k.comp f) (f.comp f))
      (ResourceConstrainedScheduling.polyAddEq ((j.comp r).comp f) hp ht))
      (ResourceConstrainedScheduling.polyAddEq ((j.comp r).comp r) ht hc))
      (polyNotB (polyNatLt ((f.comp r).comp r) hc)))
  have hrun := polyAll2 hstep hx (polyPack z hw)
    (StreamScan.polyAppend hw (polyConst (delimit [])))
  -- The innermost scan checks that an ordered pair of indices is not a reversed edge.
  have hno : IsPolyTime fun s => noMatch (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq (f.comp f) j) (polyNatEq (f.comp r) k))
  have a := f.comp r
  have hcmp : IsPolyTime fun s => compareEntries (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt ((a.comp r).comp f) (k.comp f)))
      (combine Bool.and (polyNotB (polyNatEq (a.comp f) j))
        (polyAllF hno (polyPack j (a.comp f)) (f.comp f)))
  have hrow : IsPolyTime fun s => compareRow (firstFrame s) (afterFrame s) :=
    polyAllF hcmp (polyPack (f.comp f) r) a
  have htrue : IsPolyTime fun _ : Bits => true := z.comp polyIsEmpty
  have hlen := polyAll2 (P := fun _ _ _ => true) htrue z hw (hx.comp f)
  exact combine Bool.and (combine Bool.and (combine Bool.and hwf hlen) hrun)
    (polyAllF hrow (polyPack hpre hw) hw)

private theorem poly_verify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hl := polyDecodable_list hp
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hl (polyDecodable_prod hl polyDecodable_nat)
  have he : PolyDecodable (List Entry) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ hx) (he _ hw)) (poly_check hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate length and membership -/

private theorem short {x : Bits} {i : Instance} {es : List Entry}
    (hx : bitDecode x = some i) (h : Pass i es) :
    (bitEncode es).length ≤ x.length * (10 * (x.length + 1) + 5) := by
  obtain ⟨hw, hl, hr, -⟩ := h
  have hm := (run_spec hw hr (Nat.zero_le _)).2.1
  obtain ⟨jobs, rest, he, hj, hr'⟩ := decoded_pair_parts hx
  obtain ⟨ps, k, he', -, hk⟩ := decoded_pair_parts hr'
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat k = i.2.2 from Option.some.inj hk] at hsize
  have hlen : x.length = 2 * jobs.length + 1 + (2 * ps.length + 1 + k.length) := by
    rw [he, he', List.length_append, List.length_append, length_delimit, length_delimit]
  have hn : i.1.length ≤ x.length := (decoded_list_length_le hj).trans (by omega)
  refine le_trans (b := es.length * (10 * (x.length + 1) + 5)) ?_
    (Nat.mul_le_mul_right _ (hl ▸ hn))
  clear hl hr
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨hj', -, ht, hc⟩ := hm e (by simp)
    have htail := ih fun b hb => hm b (List.mem_cons_of_mem _ hb)
    have hjSize : e.1.size ≤ e.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have htSize := Nat.size_le_size (ht.trans hc)
    have hcSize := Nat.size_le_size hc
    change (delimit (delimit (bitEncode e.1) ++
      (delimit (bitEncode e.2.1) ++ bitEncode e.2.2)) ++ bitEncode es).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, one_mul]
    omega

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME with unit weights belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceUnitWeightCompletion_mem_NP :
    precedenceUnitWeightCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 10 * (Polynomial.X + 1) + Polynomial.C 5),
    verify, poly_verify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [precedenceUnitWeightCompletionDec, verify, hx, Instance]
  | some i =>
    simp only [precedenceUnitWeightCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨es, he⟩ := pass_complete hw hf
      exact ⟨bitEncode es, by simpa using short hx he,
        (verify_iff hx (bitDecode_bitEncode es)).mpr he⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some es => exact pass_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion
