/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Unit-time dedicated-processor scheduling with a total completion time bound

This module proves that unit-time dedicated-processor scheduling with a total completion time
bound (`P|fixⱼ, pⱼ = 1|∑ Cⱼ`) is in NP. The verifier checks a certificate made of a positive
completion time for each job, the unused budget, and a permutation of the job indices used for
the pairwise conflict check.

## Main results

* `unitDedicatedProcessorCompletionTime_mem_NP` (in the namespace
  `MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime`): the decision
  problem `unitDedicatedProcessorCompletionTimeDec` is in NP.

## References

J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
doi:10.1016/0166-218X(94)90012-4, Theorem 3.5 (`P|fixⱼ, pⱼ = 1|∑ Cⱼ` is NP-hard in the strong
sense);
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Multiprocessor task problems with
dedicated processors", which lists the problem as minimal NP-hard with this attribution.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime

open UnitDedicatedProcessorMakespan (UnitDedicatedProcessorInstance WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity PolynomialEncoding FrameLoop FrameMap FrameCount StreamScan FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Bits := List Bool
private abbrev Cert := List ℕ × List ℕ × ℕ

-- Normalize each binary payload before comparing multiplicities or summing.
private def finishNat (q : Option Bool) : Bits := if q = some false then [true] else []

private def canon : Bits → Bits :=
  frameMap (fun (_ : Option Bool) b => (some b, [b])) finishNat none

private theorem canon_eq {x : Bits} {l : List ℕ} (h : bitDecode x = some l) :
    canon x = bitEncode l := by
  have aux (p : Bits) (q : Option Bool) :
      scan (fun (_ : Option Bool) b => (some b, [b])) finishNat q p =
        p ++ finishNat (p.getLast?.or q) := by
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      simp only [scan, ih, List.cons_append]
      cases p <;> simp [List.getLast?_cons]
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [canon, blocks_decode_sound hb, frameMap_frames, encode_decoded_nat_blocks]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [aux, normalizeNat]
  cases p.getLast? with
  | none => simp [finishNat]
  | some b => cases b <;> simp [finishNat]

private def unique (x : Bits) := countCheck false (canon x) [true, true]

private theorem unique_iff {x : Bits} {l : List ℕ} (h : bitDecode x = some l) :
    unique x = true ↔ l.Nodup := by
  rw [unique, canon_eq h]
  change countCheck false ((l.map bitEncode).map delimit).flatten _ = true ↔ _
  have inj : Function.Injective (bitEncode : ℕ → Bits) := by
    intro a b e
    simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := ℕ)) e
  rw [← List.nodup_map_iff inj, List.nodup_iff_count_le_one]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil]
  constructor
  · intro hall a
    by_cases ha : a ∈ l.map bitEncode
    · have := hall a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      decide
  · intro hall a _
    have := hall a
    omega

private def budget (k ts d : Bits) : Bool :=
  let ns := delimit (normalizeNat d) ++ canon ts
  Karp.SSVerify.ssCheck (delimit (normalizeNat k) ++ ns) (frameMarks ns)

private theorem budget_iff {ts : Bits} {l : List ℕ} (h : bitDecode ts = some l) (k d : Bits) :
    budget k ts d = true ↔ decodeNat d + l.sum = decodeNat k := by
  have he : bitEncode l = l.flatMap (fun a => delimit (encodeNat a)) := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih =>
      change delimit (encodeNat a) ++ bitEncode l = _
      rw [ih, List.flatMap_cons]
  have hm : frameMarks (delimit (encodeNat (decodeNat d)) ++ bitEncode l) =
      List.replicate (l.length + 1) true := by
    change frameMarks (((decodeNat d :: l).map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map, List.length_cons]
  simp only [budget, canon_eq h, normalizeNat_eq_encode_decode, hm]
  rw [he]
  change Karp.SSVerify.ssCheck (Karp.encodeSS (decodeNat d :: l) (decodeNat k)) _ = true ↔ _
  rw [Karp.SSVerify.ssCheck_encode, SSVerifierSum.pick_all _ _ (by simp), List.sum_cons]

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} (h : bitDecode x = some l) (Q : α → Prop)
    (hp : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (by
    intro b a ha
    exact Bool.eq_iff_iff.mpr ((hp b a ha).trans (by simp)))]
  simp

private def rowOK (m r : Bits) : Bool :=
  !r.isEmpty && unique r && allF (fun a b => decide (decodeNat b < decodeNat a)) m r

private theorem row_iff {r : Bits} {l : List ℕ} (h : bitDecode r = some l) (m : Bits) :
    rowOK m r = true ↔ l ≠ [] ∧ l.Nodup ∧ ∀ a ∈ l, a < decodeNat m := by
  have empty : r = [] ↔ l = [] := by
    rw [decode_list_nat] at h
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => simp
    | cons p ps => simp [Karp.SSVerify.delimit_ne_nil]
  rw [rowOK, Bool.and_eq_true, Bool.and_eq_true, unique_iff h,
    all_iff h (fun a => a < decodeNat m) (by
      intro b a ha
      rw [decide_eq_true_eq, show decodeNat b = a from Option.some.inj ha])]
  simp [empty, and_assoc]

private def separate (r s : Bits) : Bool :=
  allF (fun t a => allF (fun b c => !decide (decodeNat b = decodeNat c)) a t) s r

private theorem separate_iff {r s : Bits} {l u : List ℕ} (hr : bitDecode r = some l)
    (hs : bitDecode s = some u) :
    separate r s = true ↔ ¬ ∃ k ∈ l, k ∈ u := by
  unfold separate
  rw [all_iff hr (fun k => k ∉ u) (by
    intro a k ha
    rw [all_iff hs (fun j => k ≠ j) (by
      intro b j hb
      simp [show decodeNat a = k from Option.some.inj ha,
        show decodeNat b = j from Option.some.inj hb])]
    exact ⟨fun h hk => h k hk rfl, fun h j hj e => h (e.symm ▸ hj)⟩)]
  simp

-- A loop over indices. Out-of-range payloads are rejected separately.
private def loop (P : Bits → Bits → Bool) (c rows ids : Bits) : Bool :=
  allF (fun z j => !frameLt j (firstFrame z) || P (afterFrame z) j)
    (delimit rows ++ c) ids

private theorem loop_iff {rows ids c : Bits} {rs : List (List ℕ)} {js : List ℕ}
    {P : Bits → Bits → Bool} (hr : bitDecode rows = some rs) (hi : bitDecode ids = some js)
    (cover : ∀ j : Fin rs.length, j.val ∈ js) (Q : Fin rs.length → Prop)
    (hp : ∀ b (j : Fin rs.length), decodeNat b = j.val → (P c b = true ↔ Q j)) :
    loop P c rows ids = true ↔ ∀ j, Q j := by
  unfold loop
  rw [all_iff hi (fun n => ∀ h : n < rs.length, Q ⟨n, h⟩) (by
    intro b n hn
    have e : decodeNat b = n := Option.some.inj hn
    subst n
    rw [firstFrame_delimit, afterFrame_delimit, frameLt_decode hr]
    by_cases h : decodeNat b < rs.length
    · simpa [h] using hp b ⟨_, h⟩ rfl
    · simp [h])]
  exact ⟨fun h j => h _ (cover j) j.isLt, fun h _ _ _ => h _⟩

private def pairOK (z b : Bits) : Bool :=
  let a := firstFrame z
  let rows := firstFrame (afterFrame z)
  let ts := afterFrame (afterFrame z)
  decide (decodeNat a = decodeNat b) ||
    !decide (decodeNat (frameAt a ts) = decodeNat (frameAt b ts)) ||
    separate (frameAt a rows) (frameAt b rows)

private def jobOK (z a : Bits) : Bool :=
  loop pairOK (delimit a ++ afterFrame z) (firstFrame (afterFrame z)) (firstFrame z)

private def conflicts (rows ids ts : Bits) : Bool :=
  loop jobOK (delimit ids ++ (delimit rows ++ ts)) rows ids

private theorem at_eq {α : Type} [BitstringEncoding α] {w a : Bits} {l : List α}
    (h : bitDecode w = some l) (j : Fin l.length) (ha : decodeNat a = j.val) :
    bitDecode (frameAt a w) = some (l.get j) := by
  simpa [ha] using frameAt_decode h (j := a) (ha.symm ▸ j.isLt)

private theorem time_eq {ts a : Bits} {n : ℕ} {t : Fin n → ℕ}
    (h : bitDecode ts = some (List.ofFn t)) (j : Fin n) (ha : decodeNat a = j.val) :
    decodeNat (frameAt a ts) = t j := by
  have hl : decodeNat a < (List.ofFn t).length := by simp [ha]
  have e : decodeNat (frameAt a ts) = (List.ofFn t)[decodeNat a] :=
    Option.some.inj (frameAt_decode h hl)
  simpa [ha] using e

private theorem conflicts_iff {rows ids ts : Bits} {rs : List (List ℕ)} {js : List ℕ}
    {t : Fin rs.length → ℕ} (hr : bitDecode rows = some rs) (hi : bitDecode ids = some js)
    (ht : bitDecode ts = some (List.ofFn t)) (cover : ∀ j : Fin rs.length, j.val ∈ js) :
    conflicts rows ids ts = true ↔
      ∀ j k, j ≠ k → (∃ p ∈ rs.get j, p ∈ rs.get k) → t j ≠ t k := by
  unfold conflicts
  refine loop_iff hr hi cover _ ?_
  intro a j ha
  rw [jobOK, afterFrame_delimit, firstFrame_delimit, firstFrame_delimit]
  refine loop_iff hr hi cover _ ?_
  intro b k hb
  simp only [pairOK, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ha, hb, Fin.val_inj,
    time_eq ht j ha, time_eq ht k hb, separate_iff (at_eq hr j ha) (at_eq hr k hb)]
  constructor
  · rintro ((e | hn) | hd) hne ho
    · exact (hne e).elim
    · exact hn
    · exact (hd ho).elim
  · intro h
    by_cases e : j = k
    · exact .inl (.inl e)
    by_cases ht : t j = t k
    · exact .inr fun ho => h e ho ht
    · exact .inl (.inr ht)

private def indices (rows ids : Bits) : Bool :=
  unique ids && all2 (fun r j _ => frameLt j r) rows ids rows

private theorem indices_iff {rows ids : Bits} {rs : List (List ℕ)} {js : List ℕ}
    (hr : bitDecode rows = some rs) (hi : bitDecode ids = some js) :
    indices rows ids = true ↔ js.Nodup ∧ js.length = rs.length ∧ ∀ j ∈ js, j < rs.length := by
  rw [indices, Bool.and_eq_true, unique_iff hi,
    all2_decode (Q := fun j _ => decide (j < rs.length)) hi hr (by
      intro b _ j _ hj _
      rw [frameLt_decode hr, show decodeNat b = j from Option.some.inj hj])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ => and_congr_right fun he => ?_
  have e : (js.zip rs).map Prod.fst = js := by simp [List.map_fst_zip, he]
  constructor
  · intro h j hj
    rw [← e] at hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact h p hp
  · exact fun h p hp => h _ (List.of_mem_zip hp).1

private theorem covers {n : ℕ} {js : List ℕ}
    (h : js.Nodup ∧ js.length = n ∧ ∀ j ∈ js, j < n) (j : Fin n) : j.val ∈ js := by
  have e : js.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_range.mpr (h.2.2 a (List.mem_toFinset.mp ha))
    · simp [List.toFinset_card_of_nodup h.1, h.2.1]
  exact List.mem_toFinset.mp (e.symm ▸ Finset.mem_range.mpr j.isLt)

private def timesOK (rows ts : Bits) : Bool :=
  all2 (fun _ b _ => !b.isEmpty) [] ts rows

private theorem times_iff {rows ts : Bits} {rs : List (List ℕ)} {l : List ℕ}
    (hr : bitDecode rows = some rs) (ht : bitDecode ts = some l) :
    timesOK rows ts = true ↔ l.length = rs.length ∧ ∀ a ∈ l, 0 < a := by
  rw [timesOK, all2_decode (Q := fun a _ => decide (0 < a)) ht hr (by
    intro b _ a _ ha _
    rw [← show decodeNat b = a from Option.some.inj ha]
    apply Bool.eq_iff_iff.mpr
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun he => ?_
  have e : (l.zip rs).map Prod.fst = l := by simp [List.map_fst_zip, he]
  constructor
  · intro h a ha
    rw [← e] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact h p hp
  · exact fun h p hp => h _ (List.of_mem_zip hp).1

private def check (x w : Bits) : Bool :=
  let m := firstFrame x
  let rows := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let ids := firstFrame w
  let ts := firstFrame (afterFrame w)
  let d := afterFrame (afterFrame w)
  (!m.isEmpty && allF rowOK m rows && !k.isEmpty) &&
    indices rows ids && timesOK rows ts && budget k ts d && conflicts rows ids ts

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := UnitDedicatedProcessorInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && check q.1 q.2

private theorem polyUnique {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => unique (f s)) := by
  have hc : IsPolyTime canon := polyFrameMap _ _ _
  exact (polyPair (hf.comp hc) (polyConst [true, true])).comp (isPolyTime_countCheck false)

private theorem polyBudget {k ts d : Bits → Bits} (hk : IsPolyTime k) (ht : IsPolyTime ts)
    (hd : IsPolyTime d) : IsPolyTime (fun s => budget (k s) (ts s) (d s)) := by
  have hc : IsPolyTime canon := polyFrameMap _ _ _
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have ns := polyPack (hd.comp hn) (ht.comp hc)
  exact (polyPair (polyPack (hk.comp hn) ns) (ns.comp hm)).comp Karp.isPolyTime_ssCheck

private theorem polyLoop {P : Bits → Bits → Bool} {c rows ids : Bits → Bits}
    (hp : IsPolyTime (fun s => P (firstFrame s) (afterFrame s)))
    (hc : IsPolyTime c) (hr : IsPolyTime rows) (hi : IsPolyTime ids) :
    IsPolyTime (fun s => loop P (c s) (rows s) (ids s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h : IsPolyTime (fun s => P (afterFrame (firstFrame s)) (afterFrame s)) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack (f.comp a) a).comp hp
  unfold loop
  exact polyAllF (P := fun z j => !frameLt j (firstFrame z) || P (afterFrame z) j)
    (combine Bool.or (polyNotB (polyFrameLt a (f.comp f))) h) (polyPack hr hc) hi

private theorem polyConflicts {rows ids ts : Bits → Bits} (hr : IsPolyTime rows)
    (hi : IsPolyTime ids) (ht : IsPolyTime ts) :
    IsPolyTime (fun s => conflicts (rows s) (ids s) (ts s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have neq : IsPolyTime (fun s => !decide (decodeNat (firstFrame s) =
      decodeNat (afterFrame s))) := polyNotB (polyNatEq f a)
  have dis : IsPolyTime (fun s => allF (fun b c => !decide (decodeNat b = decodeNat c))
      (afterFrame s) (firstFrame s)) :=
    polyAllF (P := fun b c => !decide (decodeNat b = decodeNat c)) neq a f
  have j := f.comp f
  have r := (f.comp a).comp f
  have t := (f.comp a).comp a
  have pair : IsPolyTime (fun s => pairOK (firstFrame s) (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyNatEq j a)
      (polyNotB (polyNatEq (polyFrameAt j t) (polyFrameAt a t))))
      (polyAllF (P := fun u b => allF (fun v c => !decide (decodeNat v = decodeNat c)) b u)
        dis (polyFrameAt a r) (polyFrameAt j r))
  have job : IsPolyTime (fun s => jobOK (firstFrame s) (afterFrame s)) :=
    polyLoop pair (polyPack a (f.comp a)) r j
  exact polyLoop job (polyPack hi (polyPack hr ht)) hr hi

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime (fun s => check (x s) (w s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have m := hx.comp f
  have r := (hx.comp a).comp f
  have k := (hx.comp a).comp a
  have i := hw.comp f
  have t := (hw.comp a).comp f
  have d := (hw.comp a).comp a
  have row : IsPolyTime (fun s => rowOK (firstFrame s) (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNotB (a.comp polyIsEmpty)) (polyUnique a))
      (polyAllF (P := fun u b => decide (decodeNat b < decodeNat u)) (polyNatLt a f) f a)
  have form := combine Bool.and (combine Bool.and (polyNotB (m.comp polyIsEmpty))
    (polyAllF row m r)) (polyNotB (k.comp polyIsEmpty))
  have idx := combine Bool.and (polyUnique i)
    (polyAll2 (P := fun u j _ => frameLt j u) (polyFrameLt (a.comp f) f) r i r)
  have pos := polyAll2 (P := fun _ b _ => !b.isEmpty)
    (polyNotB ((a.comp f).comp polyIsEmpty)) (polyConst []) t r
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and form idx) pos)
    (polyBudget k t d)) (polyConflicts r i t)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have hn := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable UnitDedicatedProcessorInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hn)
      polyDecodable_nat)
  have cert : PolyDecodable Cert :=
    polyDecodable_prod hn (polyDecodable_prod hn polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyCheck x w)
  refine polyFromRaw h fun ⟨u, v⟩ => ?_
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem form_iff {m rows k : Bits} {rs : List (List ℕ)} (hr : bitDecode rows = some rs) :
    (!m.isEmpty && allF rowOK m rows && !k.isEmpty) = true ↔
      WellFormed (decodeNat m, rs, decodeNat k) := by
  rw [Bool.and_eq_true, Bool.and_eq_true, all_iff hr
    (fun l => l ≠ [] ∧ l.Nodup ∧ ∀ a ∈ l, a < decodeNat m) (fun _ _ h => row_iff h m)]
  simp [WellFormed, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff, and_assoc]

private theorem check_iff {x w : Bits} {m k d : ℕ} {rs : List (List ℕ)} {js l : List ℕ}
    (hx : bitDecode x = some (m, rs, k)) (hw : bitDecode w = some (js, l, d)) :
    check x w = true ↔
      (((WellFormed (m, rs, k) ∧
        (js.Nodup ∧ js.length = rs.length ∧ ∀ j ∈ js, j < rs.length)) ∧
        (l.length = rs.length ∧ ∀ a ∈ l, 0 < a)) ∧ d + l.sum = k) ∧
      conflicts (firstFrame (afterFrame x)) (firstFrame w) (firstFrame (afterFrame w)) = true := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨hr, hk⟩ := decode_pair_fields hrest
  obtain ⟨hi, hrest'⟩ := decode_pair_fields hw
  obtain ⟨ht, hd⟩ := decode_pair_fields hrest'
  unfold check
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, form_iff hr,
    indices_iff hr hi, times_iff hr ht, budget_iff ht,
    show decodeNat (firstFrame x) = m from Option.some.inj hm,
    show decodeNat (afterFrame (afterFrame x)) = k from Option.some.inj hk,
    show decodeNat (afterFrame (afterFrame w)) = d from Option.some.inj hd]

private theorem sound {x w : Bits} {i : UnitDedicatedProcessorInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (h : check x w = true) :
    WellFormed i ∧ UnitDedicatedProcessorCompletionTimeFeasible i := by
  obtain ⟨m, rs, k⟩ := i
  obtain ⟨js, l, d⟩ := c
  obtain ⟨⟨⟨⟨hf, hi⟩, hl, hp⟩, hb⟩, hc⟩ := (check_iff hx hw).mp h
  let t : Fin rs.length → ℕ := fun j => l[j.val]'(by omega)
  have he : l = List.ofFn t := by
    apply List.ext_getElem
    · simp [hl]
    · intro a ha ha'
      simp [t]
  rw [he, List.sum_ofFn] at hb
  have ht : ∀ j, 0 < t j := fun j => hp _ (List.getElem_mem _)
  obtain ⟨hj, hrest⟩ := decode_pair_fields hw
  have hts := (decode_pair_fields hrest).1
  rw [he] at hts
  have hr := (decode_pair_fields (decode_pair_fields hx).2).1
  have hc' := (conflicts_iff hr hj hts (covers hi)).mp hc
  refine ⟨hf, fun j => t j - 1, ?_, ?_⟩
  · change ∑ j, (t j - 1 + 1) ≤ k
    have e (j) : t j - 1 + 1 = t j := Nat.sub_add_cancel (ht j)
    simp only [e]
    omega
  · intro j j' hne hover
    dsimp only
    have := hc' j j' hne hover
    have := ht j
    have := ht j'
    omega

private theorem short {x : Bits} {m k : ℕ} {rs : List (List ℕ)}
    (hx : bitDecode x = some (m, rs, k)) (l : List ℕ) (hl : l.length = rs.length)
    (hb : l.sum ≤ k) :
    (bitEncode (List.range rs.length, l, k - l.sum)).length ≤ 12 * (x.length + 1) ^ 2 := by
  have hn := decoded_middle_list_length_le hx
  have hi := bounded_nat_list_encode_length_le (List.range rs.length) x.length
    (by simpa using hn) (fun _ hj => (List.mem_range.mp hj).trans_le hn)
  have hk : k.size ≤ x.length + 1 := by
    obtain ⟨p, u, rfl, _, hu⟩ := decoded_pair_parts hx
    obtain ⟨q, v, rfl, _, hv⟩ := decoded_pair_parts hu
    rw [← show decodeNat v = k from Option.some.inj hv, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    have := length_normalizeNat_le v
    simp only [List.length_append]
    omega
  have hd := (Nat.size_le_size (Nat.sub_le k l.sum)).trans hk
  have ht := list_nat_encode_length_le l (x.length + 1) fun a ha =>
    (Nat.size_le_size ((List.single_le_sum (fun b _ => Nat.zero_le b) a ha).trans hb)).trans hk
  have ht' := ht.trans (Nat.mul_le_mul_right _ (hl.le.trans hn))
  change (delimit (bitEncode (List.range rs.length)) ++
    (delimit (bitEncode l) ++ bitEncode (k - l.sum))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {x : Bits} {i : UnitDedicatedProcessorInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i)
    (h : UnitDedicatedProcessorCompletionTimeFeasible i) :
    ∃ w : Bits, w.length ≤ 12 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨m, rs, k⟩ := i
  obtain ⟨s, hb, hc⟩ := h
  let t : Fin rs.length → ℕ := fun j => s j + 1
  let l := List.ofFn t
  have hl : l.length = rs.length := List.length_ofFn
  have hs : l.sum ≤ k := by rw [show l = List.ofFn t from rfl, List.sum_ofFn]; exact hb
  let w := bitEncode (List.range rs.length, l, k - l.sum)
  have hw : bitDecode w = some (List.range rs.length, l, k - l.sum) := bitDecode_bitEncode _
  refine ⟨w, short hx l hl hs, ?_⟩
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  rw [check_iff hx hw]
  refine ⟨⟨⟨⟨hf, List.nodup_range, List.length_range, fun _ hj => List.mem_range.mp hj⟩,
    hl, ?_⟩, Nat.sub_add_cancel hs⟩, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.succ_pos _
  · obtain ⟨hj, hrest⟩ := decode_pair_fields hw
    have hr := (decode_pair_fields (decode_pair_fields hx).2).1
    refine (conflicts_iff (t := t) hr hj (decode_pair_fields hrest).1
      (fun j => List.mem_range.mpr j.isLt)).mpr ?_
    intro j j' hne ho
    have := hc j j' hne ho
    unfold t
    omega

end Helpers

/-- **UNIT-TIME DEDICATED-PROCESSOR SCHEDULING with total completion time bound (`P|fixⱼ, pⱼ = 1|∑
Cⱼ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem unitDedicatedProcessorCompletionTime_mem_NP :
    unitDedicatedProcessorCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitDedicatedProcessorInstance) x with
  | none => simp [unitDedicatedProcessorCompletionTimeDec, verify, hx]
  | some i =>
    simp only [unitDedicatedProcessorCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, h⟩
      simpa using complete hx hf h
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, Bool.and_eq_true] at hv
        exact sound hx hw hv.2

end MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorCompletionTime
