/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.Rat.Floor

/-!
# Uniform parallel machine scheduling with release dates belongs to NP

`uniformMachinesReleaseMakespan_mem_NP` uses a machine index and an integer start per job.
On a machine of speed `a / b`, scaling time by `a` makes every duration integral, so rounding
scaled starts down preserves both separation and release constraints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (size_decodeNat_le length_encode_list_le frames_of_decode)

section Helpers

private abbrev Inst := UniformMachinesReleaseMakespanInstance
private abbrev Job (i : Inst) := Fin i.1.1.length
private abbrev Machine (i : Inst) := Fin i.1.2.1.length
private abbrev Bits := List Bool
private abbrev Cert := List (ℕ × ℕ)

private def num (i : Inst) (k : Machine i) := (i.1.2.1.get k).1
private def dur (i : Inst) (k : Machine i) (t : Job i) :=
  i.1.1.get t * (i.1.2.1.get k).2

private def Valid (i : Inst) (μ : Job i → Machine i) (s : Job i → ℕ) : Prop :=
  ∀ t, release i t * num i (μ t) ≤ s t ∧
    s t + dur i (μ t) t ≤ i.1.2.2 * num i (μ t) ∧
    ∀ u, t ≠ u → μ t = μ u →
      s t + dur i (μ t) t ≤ s u ∨ s u + dur i (μ u) u ≤ s t

private theorem scaled {i : Inst} {m : ℕ} (hw : WellFormed m i) (μ : Job i → Machine i)
    (S : Job i → ℚ) (t : Job i) :
    completion i.1 μ S t * num i (μ t) = S t * num i (μ t) + dur i (μ t) t := by
  obtain ⟨ha, hb⟩ := hw.2.2.1 _ (List.get_mem _ (μ t))
  change (S t + (i.1.1.get t : ℚ) /
    ((i.1.2.1.get (μ t)).1 / ((i.1.2.1.get (μ t)).2 : ℚ))) * _ = _
  unfold num dur
  push_cast
  rw [add_mul, div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]

private theorem integral {i : Inst} {m : ℕ} (hw : WellFormed m i) :
    UniformMachinesReleaseMakespanFeasible i ↔ ∃ μ s, Valid i μ s := by
  have pos (k : Machine i) : (0 : ℚ) < num i k := by
    exact_mod_cast (hw.2.2.1 _ (List.get_mem _ k)).1
  constructor
  · rintro ⟨μ, S, hd, h⟩
    let s (t : Job i) := ⌊S t * num i (μ t)⌋₊
    have lower (t : Job i) : (s t : ℚ) ≤ S t * num i (μ t) :=
      Nat.floor_le (mul_nonneg (le_trans (Nat.cast_nonneg _) (h t).1) (pos _).le)
    have finish (t : Job i) :
        ((s t + dur i (μ t) t : ℕ) : ℚ) ≤ completion i.1 μ S t * num i (μ t) := by
      erw [scaled hw, Nat.cast_add]
      exact add_le_add_left (lower t) _
    have sep (t u : Job i) (e : μ t = μ u) (g : completion i.1 μ S t ≤ S u) :
        s t + dur i (μ t) t ≤ s u := by
      apply Nat.le_floor
      exact (finish t).trans (by rw [e]; exact mul_le_mul_of_nonneg_right g (pos _).le)
    refine ⟨μ, s, fun t => ⟨Nat.le_floor ?_, ?_, fun u ne e =>
      (hd t u ne e).imp (sep t u e) (sep u t e.symm)⟩⟩
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (h t).1 (pos _).le
    · exact_mod_cast (finish t).trans (mul_le_mul_of_nonneg_right (h t).2 (pos (μ t)).le)
  · rintro ⟨μ, s, h⟩
    let S (t : Job i) : ℚ := s t / (num i (μ t) : ℚ)
    have start (t : Job i) : S t * num i (μ t) = s t := div_mul_cancel₀ _ (pos _).ne'
    have sep (t u : Job i) (e : μ t = μ u) (g : s t + dur i (μ t) t ≤ s u) :
        completion i.1 μ S t ≤ S u := by
      apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      rw [scaled hw, start, e, start, ← e]
      exact_mod_cast g
    refine ⟨μ, S, fun t u ne e => ((h t).2.2 u ne e).imp (sep t u e) (sep u t e.symm),
      fun t => ⟨?_, ?_⟩⟩
    · apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      erw [start]
      exact_mod_cast (h t).1
    · apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      erw [scaled hw, start]
      exact_mod_cast (h t).2.1

private def count (x : Bits) := encodeNat (frameMarks x).length

private def indices (x : Bits) := bitEncode (List.range (frameMarks x).length)

private theorem marks {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : (frameMarks x).length = l.length := by
  obtain ⟨bs, rfl, hb⟩ := frames_of_decode h
  rw [frameMarks_frames, List.length_replicate, hb.length_eq]

private theorem every {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) (P : Bits → Bits → Bool) (c : Bits) :
    allF P c (indices x) ↔ ∀ t : Fin l.length, P c (encodeNat t.val) := by
  unfold indices
  rw [marks h]
  have he (n : ℕ) : allF P c (bitEncode (List.range n)) =
      (List.range n).all (fun j => P c (encodeNat j)) := by
    change allF P c ((((List.range n).map (fun j => encodeNat j)).map delimit).flatten) = _
    rw [allF, undelimitBlocks_flatten_delimit]
    simp [Function.comp_def]
  rw [he, List.all_eq_true]
  simp only [List.mem_range]
  exact ⟨fun g t => g _ t.isLt, fun g j hj => g ⟨j, hj⟩⟩

private theorem polyMarks : IsPolyTime frameMarks := polyScan _ _ _

private theorem polyCount : IsPolyTime count := by
  unfold count
  have h := polyMarks.comp (CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame)
  simpa only [Function.comp_def, show ∀ b, firstFrame (delimit b) = b from
    fun b => by simpa using firstFrame_delimit b []] using h

private theorem polyIndices : IsPolyTime indices := by
  have h := polyTabulate polyMarks (polyConst [])
    (f := fun j _ => delimit (encodeNat j.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  convert h using 2 with x
  change (((List.range _).map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private def jobs (z : Bits) := firstFrame (firstFrame (firstFrame z))
private def speeds (z : Bits) := firstFrame (afterFrame (firstFrame (firstFrame z)))
private def deadline (z : Bits) := afterFrame (afterFrame (firstFrame (firstFrame z)))
private def dates (z : Bits) := afterFrame (firstFrame z)
private def mach (z j : Bits) := firstFrame (frameAt j (afterFrame z))
private def beginAt (z j : Bits) := afterFrame (frameAt j (afterFrame z))
private def rate (z j : Bits) := frameAt (mach z j) (speeds z)
private def times (x y : Bits) := encodeNat (decodeNat x * decodeNat y)
private def finish (z j : Bits) := encodeNat (decodeNat (beginAt z j) +
  decodeNat (times (frameAt j (jobs z)) (afterFrame (rate z j))))
private def leB (x y : Bits) := !decide (decodeNat y < decodeNat x)

private def apart (q k : Bits) : Bool :=
  let z := afterFrame q
  let j := firstFrame q
  decide (decodeNat j = decodeNat k) ||
    !decide (decodeNat (mach z j) = decodeNat (mach z k)) ||
    leB (finish z j) (beginAt z k) || leB (finish z k) (beginAt z j)

private def jobOK (z j : Bits) : Bool :=
  leB (times (frameAt j (dates z)) (firstFrame (rate z j))) (beginAt z j) &&
    leB (finish z j) (times (deadline z) (firstFrame (rate z j))) &&
    allF apart (delimit j ++ z) (indices (jobs z))

private def positivePair (_ p : Bits) :=
  decide (decodeNat [] < decodeNat (firstFrame p)) &&
    decide (decodeNat [] < decodeNat (afterFrame p))

private def check (m : ℕ) (z : Bits) :=
  allF (fun _ p => decide (decodeNat [] < decodeNat p)) [] (jobs z) &&
  frameCountEq (encodeNat m) (speeds z) &&
  allF positivePair [] (speeds z) &&
  frameCountEq (count (jobs z)) (dates z) &&
  allF (fun c j => frameLt (mach c j) (speeds c)) z (indices (jobs z)) &&
  allF jobOK z (indices (jobs z))

private def verify (m : ℕ) (p : Bits × Bits) :=
  (bitDecode (α := Inst) p.1).isSome &&
    check m (delimit p.1 ++ p.2)

private theorem polyJobs {z : Bits → Bits} (hz : IsPolyTime z) : IsPolyTime fun x => jobs (z x) :=
  ((hz.comp polyFirstFrame).comp polyFirstFrame).comp polyFirstFrame

private theorem polySpeeds {z : Bits → Bits} (hz : IsPolyTime z) :
    IsPolyTime fun x => speeds (z x) :=
  (((hz.comp polyFirstFrame).comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyMach {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
    IsPolyTime fun x => mach (z x) (j x) :=
  (polyFrameAt hj (hz.comp polyAfterFrame)).comp polyFirstFrame

private theorem polyBegin {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
    IsPolyTime fun x => beginAt (z x) (j x) :=
  (polyFrameAt hj (hz.comp polyAfterFrame)).comp polyAfterFrame

private theorem polyRate {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
    IsPolyTime fun x => rate (z x) (j x) :=
  polyFrameAt (polyMach hz hj) (polySpeeds hz)

private theorem polyFinish {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
    IsPolyTime fun x => finish (z x) (j x) :=
  polyEncodeAdd (polyBegin hz hj)
    (polyEncodeMul (polyFrameAt hj (polyJobs hz)) ((polyRate hz hj).comp polyAfterFrame))

private theorem polyLe {z j : Bits → Bits} (hz : IsPolyTime z) (hj : IsPolyTime j) :
    IsPolyTime fun x => leB (z x) (j x) := polyNotB (polyNatLt hj hz)

private theorem polyApart : IsPolyTime fun q => apart (firstFrame q) (afterFrame q) := by
  have hz := polyFirstFrame.comp polyAfterFrame
  have hj := polyFirstFrame.comp polyFirstFrame
  have hk := polyAfterFrame
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq hj hk)
    (polyNotB (polyNatEq (polyMach hz hj) (polyMach hz hk))))
    (polyLe (polyFinish hz hj) (polyBegin hz hk)))
    (polyLe (polyFinish hz hk) (polyBegin hz hj))

private theorem polyJobOK : IsPolyTime fun q => jobOK (firstFrame q) (afterFrame q) := by
  have hz := polyFirstFrame
  have hj := polyAfterFrame
  have ha := (polyRate hz hj).comp hz
  have hr := (hz.comp hz).comp hj
  have hd := (((hz.comp hz).comp hz).comp hj).comp hj
  exact combine Bool.and (combine Bool.and
    (polyLe (polyEncodeMul (polyFrameAt hj hr) ha) (polyBegin hz hj))
    (polyLe (polyFinish hz hj) (polyEncodeMul hd ha)))
    (polyAllF (P := apart) polyApart (polyPack hj hz) ((polyJobs hz).comp polyIndices))

private theorem polyCheck (m : ℕ) {z : Bits → Bits} (hz : IsPolyTime z) :
    IsPolyTime fun x => check m (z x) := by
  have hp := polyJobs hz
  have hs := polySpeeds hz
  have hn := hp.comp polyCount
  have hi := hp.comp polyIndices
  have h₁ := polyAllF (P := fun _ p => decide (decodeNat [] < decodeNat p))
    (polyNatLt (polyConst []) polyAfterFrame) (polyConst []) hp
  have h₂ := polyAllF (P := positivePair) (combine Bool.and
    (polyNatLt (polyConst []) (polyAfterFrame.comp polyFirstFrame))
    (polyNatLt (polyConst []) (polyAfterFrame.comp polyAfterFrame))) (polyConst []) hs
  have h₃ := polyAllF (P := fun c k => frameLt (mach c k) (speeds c))
    (polyFrameLt (polyMach polyFirstFrame polyAfterFrame) (polySpeeds polyFirstFrame)) hz hi
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and h₁ (polyFrameCountEq (polyConst (encodeNat m)) hs)) h₂)
    (polyFrameCountEq hn ((hz.comp polyFirstFrame).comp polyAfterFrame)))
    h₃) (polyAllF (P := jobOK) polyJobOK hz hi)

private theorem polyVerify (m : ℕ) : IsPolyTime (verify m) := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp unpack
  have hw := polyAfterFrame.comp unpack
  have ns := polyDecodable_list polyDecodable_nat
  have ps := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_prod ns (polyDecodable_prod ps polyDecodable_nat)) ns
  refine polyFromRaw (combine Bool.and (inst _ hx)
    (polyCheck m (polyPack hx hw))) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem atIndex {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) {b : Bits} {n : ℕ} (e : decodeNat b = n) (hn : n < l.length) :
    bitDecode (frameAt b x) = some l[n] := by
  subst n
  exact frameAt_decode h hn

private theorem natVal {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private def idx {n : ℕ} (t : Fin n) := encodeNat t.val

private theorem jobSpec {i : Inst} {v : Bits}
    (hp : bitDecode (jobs v) = some i.1.1) (hs : bitDecode (speeds v) = some i.1.2.1)
    (hr : bitDecode (dates v) = some i.2) (hd : bitDecode (deadline v) = some i.1.2.2)
    (hl : i.2.length = i.1.1.length) (μ : Job i → Machine i) (s : Job i → ℕ)
    (hm : ∀ t, decodeNat (mach v (idx t)) = (μ t).val)
    (ht : ∀ t, decodeNat (beginAt v (idx t)) = s t) :
    allF jobOK v (indices (jobs v)) ↔ Valid i μ s := by
  have rateEq (t : Job i) :
      bitDecode (rate v (idx t)) = some (i.1.2.1.get (μ t)) :=
    atIndex hs (hm t) (μ t).isLt
  have endEq (t : Job i) : decodeNat (finish v (idx t)) = s t + dur i (μ t) t := by
    have p := natVal (atIndex hp (decode_encodeNat t.val) t.isLt)
    unfold finish times
    rw [decode_encodeNat, decode_encodeNat, ht, natVal (decode_pair_fields (rateEq t)).2]
    exact congrArg (fun a => s t + a * (i.1.2.1.get (μ t)).2) p
  have dateEq (t : Job i) : decodeNat (frameAt (idx t) (dates v)) = release i t := by
    have hlt : t.val < i.2.length := hl.symm ▸ t.isLt
    unfold idx
    rw [natVal (atIndex hr (decode_encodeNat t.val) hlt)]
    simp [release, List.getD, List.getElem?_eq_getElem hlt]
  rw [every hp]
  unfold Valid
  apply forall_congr'
  intro t
  change jobOK v (idx t) = true ↔ _
  simp only [jobOK, Bool.and_eq_true, every hp, leB, times, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decode_encodeNat, dateEq, ht, endEq, natVal hd,
    natVal (decode_pair_fields (rateEq t)).1, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun u => ?_))
  change apart (delimit (idx t) ++ v) (idx u) = true ↔ _
  simp only [apart, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, leB,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, hm, ht, endEq,
    Fin.val_inj]
  simp only [idx, decode_encodeNat, Fin.val_inj]
  tauto

private theorem checkSpec {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    (m : ℕ) (w : Bits) :
    verify m (x, w) ↔ WellFormed m i ∧ ∃ (μ : Job i → Machine i) (s : Job i → ℕ),
      (∀ t, decodeNat (mach (delimit x ++ w) (idx t)) = (μ t).val) ∧
      (∀ t, decodeNat (beginAt (delimit x ++ w) (idx t)) = s t) ∧ Valid i μ s := by
  let v := delimit x ++ w
  have h := decode_pair_fields hx
  have g := decode_pair_fields h.1
  have d := decode_pair_fields g.2
  have hp : bitDecode (jobs v) = some i.1.1 := by simpa [jobs, v] using g.1
  have hs : bitDecode (speeds v) = some i.1.2.1 := by simpa [speeds, v] using d.1
  have hr : bitDecode (dates v) = some i.2 := by simpa [dates, v] using h.2
  have hd : bitDecode (deadline v) = some i.1.2.2 := by simpa [deadline, v] using d.2
  have a := allF_decode (P := fun _ p => decide (decodeNat [] < decodeNat p))
    (Q := fun n => decide (0 < n)) (c := []) hp fun b n hb => by rw [natVal hb]; rfl
  have b := allF_decode (P := positivePair)
    (Q := fun p => decide (0 < p.1) && decide (0 < p.2)) (c := []) hs fun p q hq => by
      unfold positivePair
      rw [natVal (decode_pair_fields hq).1, natVal (decode_pair_fields hq).2]
      rfl
  simp only [verify, hx, Option.isSome_some, Bool.true_and]
  change check m v = true ↔ _
  simp only [check, Bool.and_eq_true, a, b, List.all_eq_true, frameCountEq_decode hs,
    frameCountEq_decode hr, count, marks hp, decode_encodeNat, decide_eq_true_eq,
    every hp (fun c j => frameLt (mach c j) (speeds c)), frameLt_decode hs]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha, hm⟩, hb⟩, hl⟩, hk⟩, hj⟩
    let μ : Job i → Machine i := fun t => ⟨_, hk t⟩
    let s : Job i → ℕ := fun t => decodeNat (beginAt v (idx t))
    exact ⟨⟨ha, hm, hb, hl⟩, μ, s, fun _ => rfl, fun _ => rfl,
      (jobSpec hp hs hr hd hl μ s (fun _ => rfl) (fun _ => rfl)).mp hj⟩
  · rintro ⟨⟨ha, hm, hb, hl⟩, μ, s, hk, ht, hj⟩
    refine ⟨⟨⟨⟨⟨ha, hm⟩, hb⟩, hl⟩, fun t => ?_⟩,
      (jobSpec hp hs hr hd hl μ s hk ht).mpr hj⟩
    exact (hk t).symm ▸ (μ t).isLt

private def cert {i : Inst} (μ : Job i → Machine i) (s : Job i → ℕ) : Cert :=
  List.ofFn fun t => ((μ t).val, s t)

private theorem certSize {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    {m : ℕ} (hm : 2 ≤ m) (hw : WellFormed m i)
    {μ : Job i → Machine i} {s : Job i → ℕ} (h : Valid i μ s) :
    (bitEncode (cert μ s)).length ≤ x.length * (2 * (4 * m * (x.length + 1)) + 1) := by
  obtain ⟨y, r, ex, hy, -⟩ := decoded_pair_parts hx
  obtain ⟨p, q, ey, hp, hq⟩ := decoded_pair_parts hy
  obtain ⟨a, b, eq, ha, hb⟩ := decoded_pair_parts hq
  have len : p.length ≤ x.length ∧ a.length ≤ x.length ∧ b.length ≤ x.length := by
    simp only [ex, ey, eq, List.length_append, length_delimit]
    omega
  have hn := (decoded_list_length_le hp).trans len.1
  have hk : i.1.2.2.size ≤ x.length + 1 := by
    rw [← natVal hb]
    exact (size_decodeNat_le _).trans (Nat.succ_le_succ len.2.2)
  have sum := sum_le_of_decode (fun v : ℕ × ℕ => v.1.size) (by
    intro l v hv
    obtain ⟨u, w, rfl, hu, -⟩ := decoded_pair_parts hv
    rw [← natVal hu, List.length_append, length_delimit]
    have := size_decodeNat_le u
    omega) ha
  refine (length_encode_list_le (4 * m * (x.length + 1)) _ ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [cert] using hn))
  intro e he
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
  have ha' : (num i (μ t)).size ≤ x.length := by
    refine le_trans ?_ (sum.trans len.2.1)
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ (μ t)))
  have ht : (s t).size ≤ x.length + 1 + x.length := by
    rw [Nat.size_le, pow_add]
    exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans (h t).2.1)
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp hk) (Nat.size_le.mp ha'))
  have hμ : (μ t).val.size ≤ m :=
    Nat.size_le.mpr (lt_trans ((μ t).isLt.trans_eq hw.2.1) Nat.lt_two_pow_self)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mul_le_mul_right x.length (show 2 ≤ 4 * m by omega)
  omega

private theorem accepts {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    {m : ℕ} (hw : WellFormed m i) {μ : Job i → Machine i} {s : Job i → ℕ}
    (h : Valid i μ s) : verify m (x, bitEncode (cert μ s)) := by
  have field (t : Job i) :
      bitDecode (frameAt (idx t) (bitEncode (cert μ s))) = some ((μ t).val, s t) := by
    have ht : t.val < (cert μ s).length := by simp [cert]
    have e := atIndex (bitDecode_bitEncode (cert μ s)) (decode_encodeNat t.val) ht
    simpa [cert, idx] using e
  refine (checkSpec hx m _).mpr ⟨hw, μ, s, fun t => ?_, fun t => ?_, h⟩
  · rw [mach, afterFrame_delimit]
    exact natVal (decode_pair_fields (field t)).1
  · rw [beginAt, afterFrame_delimit]
    exact natVal (decode_pair_fields (field t)).2

end Helpers

/-- **UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) belongs to NP for
every fixed number `m ≥ 2` of machines.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem uniformMachinesReleaseMakespan_mem_NP (m : ℕ) (hm : 2 ≤ m) :
    uniformMachinesReleaseMakespanDec m ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.X * (2 * (Polynomial.C (4 * m) * (Polynomial.X + 1)) + 1),
    verify m, polyVerify m, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [uniformMachinesReleaseMakespanDec, hx, verify]
  | some i =>
    simp only [uniformMachinesReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨μ, s, h⟩ := (integral hw).mp hf
      exact ⟨bitEncode (cert μ s), by simpa using certSize hx hm hw h, accepts hx hw h⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨hw, μ, s, -, -, hv⟩ := (checkSpec hx m w).mp h
      exact ⟨hw, (integral hw).mpr ⟨μ, s, hv⟩⟩

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
