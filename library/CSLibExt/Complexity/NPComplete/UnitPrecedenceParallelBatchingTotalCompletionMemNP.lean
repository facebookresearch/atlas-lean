/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Count

/-!
# Unit parallel batching with precedence and total completion time belongs to NP

A job's positive batch number is its completion time: batch `c` starts at `c - 1`.
Unused batch numbers represent idle time. The certificate lists these numbers in job order,
with their proposed sum and a unary copy of the capacity. The latter is short since `b < n`.
The SUBSET-SUM verifier with all entries selected both checks the sum by binary addition and
requires canonical number encodings. Thus counting equal frames really counts equal batch
numbers, even though the instance decoder itself accepts noncanonical binary naturals.

Strict increase on listed edges rules out loops. Transitivity is checked separately, since the
input must list a strict partial order, not just a set of generating edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance Task Prec
  taskLength running)
open PrecedenceConstrainedSchedulingTotalCompletion
  (PrecedenceConstrainedSchedulingTotalCompletionFeasible)
open UnitPrecedenceParallelBatchingMakespan (WellFormed)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan FrameCount
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick ssCheck_encode decodeSS_eq_some)

private abbrev Bits := List Bool
private abbrev Instance := PrecedenceConstrainedSchedulingInstance

/-! ### Checks on frames -/

private def sameEdge (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))

-- The context holds the edge list and the first edge of a possible two-edge path.
private def shortcut (ctx q : Bits) : Bool :=
  let p := afterFrame ctx
  !decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)) ||
    anyF sameEdge (delimit (firstFrame p) ++ afterFrame q) (firstFrame ctx)

private def closed (es : Bits) : Bool :=
  allF (fun e p => allF shortcut (delimit e ++ p) e) es es

private def increasing (cs p : Bits) : Bool :=
  frameLt (firstFrame p) cs && frameLt (afterFrame p) cs &&
    decide (decodeNat (frameAt (firstFrame p) cs) < decodeNat (frameAt (afterFrame p) cs))

private def sumCheck (y : Bits) : Bool := ssCheck y (frameMarks (afterFrame y))

private def tests (jobs b es k u y : Bits) : Bool :=
  let cs := afterFrame y
  allF (fun _ a => decide (decodeNat a = 1)) [] jobs &&
    (decide (0 < decodeNat b) && frameLt b jobs) && decide (0 < decodeNat k) &&
    all2 (fun _ _ _ => true) [] jobs cs && allF (fun _ c => decide (0 < decodeNat c)) [] cs &&
    countCheck false cs (true :: frameMarks u) &&
    !decide (decodeNat k < decodeNat (firstFrame y)) && allF increasing cs es && closed es

private def verify (q : Bits × Bits) : Bool :=
  let b := firstFrame (afterFrame q.1)
  let rest := afterFrame (afterFrame q.1)
  let u := firstFrame q.2
  let y := afterFrame q.2
  (bitDecode (α := Instance) q.1).isSome && frameCountEq b u && sumCheck y &&
    tests (firstFrame q.1) b (firstFrame rest) (afterFrame rest) u y

/-! ### Polynomial time -/

private theorem polyClosed {e : Bits → Bits} (he : IsPolyTime e) :
    IsPolyTime fun s => closed (e s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hEq : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have hCut : IsPolyTime fun s => shortcut (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((f.comp a).comp a) (a.comp f)))
      (polyAnyF hEq (polyPack ((f.comp a).comp f) (a.comp a)) (f.comp f))
  exact polyAllF (P := fun es p => allF shortcut (delimit es ++ p) es)
    (polyAllF hCut (polyPack f a) f) he he

private theorem polyTests {j b e k u y : Bits → Bits} (hj : IsPolyTime j) (hb : IsPolyTime b)
    (he : IsPolyTime e) (hk : IsPolyTime k) (hu : IsPolyTime u) (hy : IsPolyTime y) :
    IsPolyTime fun s => tests (j s) (b s) (e s) (k s) (u s) (y s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have cs := hy.comp a
  have empty := polyConst []
  have hInc : IsPolyTime fun s => increasing (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (a.comp f) f) (polyFrameLt (a.comp a) f))
      (polyNatLt (polyFrameAt (a.comp f) f) (polyFrameAt (a.comp a) f))
  have hJobs := polyAllF (P := fun _ p => decide (decodeNat p = 1))
    (polyNatEq a (polyConst [true])) empty hj
  have hData := combine Bool.and (combine Bool.and hJobs
    (combine Bool.and (polyNatLt empty hb) (polyFrameLt hb hj))) (polyNatLt empty hk)
  have hLen := polyAll2 (P := fun _ _ _ => true) (empty.comp polyIsEmpty) empty hj cs
  have hPos := polyAllF (P := fun _ p => decide (0 < decodeNat p)) (polyNatLt empty a) empty cs
  have hCap : IsPolyTime fun s => countCheck false (afterFrame (y s)) (true :: frameMarks (u s)) :=
    (polyPair cs (polyAppend (polyConst [true]) (hu.comp (polyScan marksStep (fun _ => []) false))))
      |>.comp (isPolyTime_countCheck false)
  have hSched := combine Bool.and (combine Bool.and (combine Bool.and hData hLen) hPos) hCap
  exact combine Bool.and (combine Bool.and (combine Bool.and hSched
    (polyNotB (polyNatLt hk (hy.comp f)))) (polyAllF hInc cs he)) (polyClosed he)

private theorem polyVerify : IsPolyTime verify := by
  have dec : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) polyDecodable_nat))
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have w := polyAfterFrame.comp raw
  have b := (x.comp polyAfterFrame).comp polyFirstFrame
  have r := (x.comp polyAfterFrame).comp polyAfterFrame
  have u := w.comp polyFirstFrame
  have y := w.comp polyAfterFrame
  have hSum := (polyPair y ((y.comp polyAfterFrame).comp (polyScan marksStep (fun _ => []) false)))
    |>.comp isPolyTime_ssCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (dec _ x)
    (polyFrameCountEq b u)) hSum) (polyTests (x.comp polyFirstFrame) b (r.comp polyFirstFrame)
      (r.comp polyAfterFrame) u y)
  refine polyFromRaw h ?_
  rintro ⟨v, z⟩
  have pair : bitEncode (v, z) = delimit (bitEncode v) ++ bitEncode z := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-! ### Interpreting the checks -/

private theorem sumEncoding (cs : List ℕ) (t : ℕ) :
    encodeSS cs t = delimit (encodeNat t) ++ bitEncode cs := by
  change _ = _ ++ ((cs.map encodeNat).map delimit).flatten
  simp [encodeSS, List.flatMap_def, Function.comp_def]

private theorem sumCheck_iff (y : Bits) :
    sumCheck y = true ↔ ∃ cs : List ℕ, y = encodeSS cs cs.sum := by
  have exactSum (cs : List ℕ) (t : ℕ) : sumCheck (encodeSS cs t) = true ↔ cs.sum = t := by
    have full : pick cs (List.replicate cs.length true) = cs := by
      induction cs with
      | nil => rfl
      | cons c cs ih => simp [List.replicate_succ, pick, ih]
    rw [sumCheck, ssCheck_encode, sumEncoding, afterFrame_delimit]
    change (pick cs (frameMarks ((cs.map encodeNat).map delimit).flatten)).sum = t ↔ _
    rw [frameMarks_frames, List.length_map, full]
  constructor
  · intro h
    cases hd : Cslib.Complexity.Karp.SSVerify.decodeSS y with
    | none => simp [sumCheck, ssCheck, hd] at h
    | some z =>
      obtain ⟨cs, t⟩ := z
      obtain rfl := decodeSS_eq_some.mp hd
      exact ⟨cs, by rw [(exactSum cs t).mp h]⟩
  · rintro ⟨cs, rfl⟩
    exact (exactSum cs _).mpr rfl

private theorem allFrames {α : Type} [BitstringEncoding α] {xs c : Bits} {as : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode xs = some as)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c xs = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun p a hp =>
    Bool.eq_iff_iff.mpr (by simpa using h p a hp))]
  simp

private theorem endpoints {p : Bits} {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    decodeNat (firstFrame p) = e.1 ∧ decodeNat (afterFrame p) = e.2 := by
  obtain ⟨h, h'⟩ := decode_pair_fields hp
  exact ⟨Option.some.inj h, Option.some.inj h'⟩

private theorem closed_iff {es : Bits} {E : List (ℕ × ℕ)} (he : bitDecode es = some E) :
    closed es = true ↔ ∀ p ∈ E, ∀ q ∈ E, p.2 = q.1 → (p.1, q.2) ∈ E := by
  apply allFrames he
  intro p a hp
  apply allFrames he
  intro q b hq
  obtain ⟨ha, ha'⟩ := endpoints hp
  obtain ⟨hb, hb'⟩ := endpoints hq
  simp only [shortcut, firstFrame_delimit, afterFrame_delimit, ha', hb]
  rw [anyF_decode (Q := fun z => decide ((a.1, b.2) = z)) he (by
    intro r z hr
    obtain ⟨hz, hz'⟩ := endpoints hr
    simp [sameEdge, ha, hb', hz, hz', Prod.ext_iff])]
  by_cases h : a.2 = b.1 <;> simp [h]

private theorem increasing_iff {p : Bits} {e : ℕ × ℕ} (hp : bitDecode p = some e)
    (cs : List ℕ) : increasing (bitEncode cs) p = true ↔
      e.1 < cs.length ∧ e.2 < cs.length ∧ cs.getD e.1 0 < cs.getD e.2 0 := by
  obtain ⟨h₁, h₂⟩ := endpoints hp
  have lookup (j : Bits) (h : decodeNat j < cs.length) :
      decodeNat (frameAt j (bitEncode cs)) = cs.getD (decodeNat j) 0 := by
    have hv := frameAt_decode (bitDecode_bitEncode cs) h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact Option.some.inj hv
  simp only [increasing, frameLt_decode (bitDecode_bitEncode cs), Bool.and_eq_true,
    decide_eq_true_eq, ← h₁, ← h₂]
  constructor
  · rintro ⟨⟨h, h'⟩, lt⟩
    exact ⟨h, h', by rwa [lookup _ h, lookup _ h'] at lt⟩
  · rintro ⟨h, h', lt⟩
    exact ⟨⟨h, h'⟩, by rwa [lookup _ h, lookup _ h']⟩

private theorem capacity_iff (cs : List ℕ) {u b : Bits} (hu : frameCountEq b u = true) :
    countCheck false (bitEncode cs) (true :: frameMarks u) = true ↔
      ∀ c, cs.count c ≤ decodeNat b := by
  obtain ⟨ps, hps, hn⟩ : ∃ ps, undelimitBlocks u = some ps ∧ ps.length = decodeNat b := by
    cases h : undelimitBlocks u with
    | none => simp [frameCountEq, h] at hu
    | some ps => exact ⟨ps, rfl, by simpa [frameCountEq, h] using hu⟩
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  change countCheck false ((cs.map encodeNat).map delimit).flatten _ = true ↔ _
  rw [blocks_decode_sound hps, frameMarks_frames, countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply,
    List.count_map_of_injective _ _ inj,
    List.length_cons, List.length_replicate, hn, beq_iff_eq, decide_eq_false_iff_not,
    Nat.not_le, Nat.lt_succ_iff]
  exact ⟨fun h c => by
    by_cases hc : c ∈ cs
    · exact h c hc
    · simp [List.count_eq_zero_of_not_mem hc], fun h c _ => h c⟩

private def Valid (i : Instance) (cs : List ℕ) : Prop :=
  (∀ l ∈ i.1, l = 1) ∧ (0 < i.2.1 ∧ i.2.1 < i.1.length) ∧ 0 < i.2.2.2 ∧
    i.1.length = cs.length ∧ (∀ c ∈ cs, 0 < c) ∧ (∀ c, cs.count c ≤ i.2.1) ∧
    cs.sum ≤ i.2.2.2 ∧ (∀ p ∈ i.2.2.1, p.1 < cs.length ∧ p.2 < cs.length ∧
      cs.getD p.1 0 < cs.getD p.2 0) ∧
    ∀ p ∈ i.2.2.1, ∀ q ∈ i.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.2.1

private theorem tests_iff {x u : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hu : frameCountEq (firstFrame (afterFrame x)) u = true) (cs : List ℕ) :
    tests (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) u (encodeSS cs cs.sum) = true ↔ Valid i cs := by
  obtain ⟨jobs, b, es, k⟩ := i
  obtain ⟨hj, hr⟩ := decode_pair_fields hx
  obtain ⟨hb, hr'⟩ := decode_pair_fields hr
  obtain ⟨he, hk⟩ := decode_pair_fields hr'
  have eb : decodeNat (firstFrame (afterFrame x)) = b := Option.some.inj hb
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = k := Option.some.inj hk
  have enc := sumEncoding cs cs.sum
  have hc := bitDecode_bitEncode cs
  have unit : allF (fun _ a => decide (decodeNat a = 1)) [] (firstFrame x) = true ↔
      ∀ l ∈ jobs, l = 1 := by
    apply allFrames hj
    intro p a hp
    simp [show decodeNat p = a from Option.some.inj hp]
  have pos : allF (fun _ c => decide (0 < decodeNat c)) [] (bitEncode cs) = true ↔
      ∀ c ∈ cs, 0 < c := by
    apply allFrames hc
    intro p a hp
    simp [show decodeNat p = a from Option.some.inj hp]
  have edges := allFrames (P := increasing) (c := bitEncode cs) he
    (fun _ _ hp => increasing_iff hp cs)
  simp only [tests, enc, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, unit, pos,
    frameLt_decode hj, all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) hj hc
      (fun _ _ _ _ _ _ => rfl),
    capacity_iff cs hu, ek, eb, decode_encodeNat, edges, closed_iff he, Valid]
  simp [and_assoc]

/-! ### From batch numbers to start times and back -/

private def completions {i : Instance} (σ : Task i → ℕ) : List ℕ :=
  List.ofFn fun t => σ t + 1

private theorem batch_at {i : Instance} (σ : Task i → ℕ) (t : Task i) :
    (completions (i := i) σ).getD t.val 0 = σ t + 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [completions])]
  simp [completions]

private theorem batch_size {i : Instance} (σ : Task i → ℕ) (hl : ∀ l ∈ i.1, l = 1) (u : ℕ) :
    (completions (i := i) σ).count (u + 1) = (running i σ u).card := by
  rw [completions, List.count_ofFn, running]
  congr 1
  ext t
  have ht : taskLength i t = 1 := hl _ (List.get_mem _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht]
  omega

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingTotalCompletionFeasible i) : ∃ cs, Valid i cs := by
  obtain ⟨⟨hl, hb, he, ho, hk⟩, hn⟩ := hw
  obtain ⟨σ, hcap, hprec, hsum⟩ := hf
  have one (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ _)
  simp only [one] at hprec hsum
  let cs := completions (i := i) σ
  have len : cs.length = i.1.length := List.length_ofFn
  have pos : ∀ c ∈ cs, 0 < c := by simp [cs, completions, List.mem_ofFn]
  refine ⟨cs, hl, ⟨hb, hn⟩, hk, len.symm, pos, ?_, ?_, ?_, ?_⟩
  · rintro (_ | u)
    · have h : 0 ∉ cs := fun h => lt_irrefl _ (pos 0 h)
      simp [List.count_eq_zero_of_not_mem h]
    · rw [show cs = completions (i := i) σ from rfl, batch_size σ hl]
      exact hcap u
  · simpa only [cs, completions, List.sum_ofFn] using hsum
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb'⟩ := he _ hp
    rw [len]
    refine ⟨ha, hb', ?_⟩
    have h := hprec ⟨a, ha⟩ ⟨b, hb'⟩ hp
    rw [batch_at (i := i) σ ⟨a, ha⟩, batch_at (i := i) σ ⟨b, hb'⟩]
    exact Nat.lt_succ_of_le h
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (rfl : b = c)
    exact ho.trans ⟨a, (he _ hp).1⟩ ⟨b, (he _ hp).2⟩ ⟨d, (he _ hq).2⟩ hp hq

private theorem sound {i : Instance} {cs : List ℕ} (h : Valid i cs) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingTotalCompletionFeasible i := by
  obtain ⟨hl, ⟨hb, hn⟩, hk, len, pos, hcap, hsum, he, htr⟩ := h
  have repr (n : ℕ) (hn : n = cs.length) :
      ∃ σ : Fin n → ℕ, cs = List.ofFn (fun t => σ t + 1) := by
    subst n
    refine ⟨fun t => cs.get t - 1, ?_⟩
    conv_lhs => rw [← List.ofFn_get cs]
    exact congrArg List.ofFn (funext fun t => (Nat.sub_add_cancel (pos _ (cs.get_mem t))).symm)
  obtain ⟨σ, hσ⟩ := repr _ len
  have one (t : Task i) : taskLength i t = 1 := hl _ (List.get_mem _ _)
  have prec (a b : Task i) (hp : Prec i a b) : σ a + 1 ≤ σ b := by
    have lt := (he (a.val, b.val) hp).2.2
    change cs.getD a.val 0 < cs.getD b.val 0 at lt
    rw [show cs = completions (i := i) σ from hσ, batch_at σ a, batch_at σ b] at lt
    exact Nat.le_of_lt_succ lt
  refine ⟨⟨⟨hl, hb, ?_, { irrefl := ?_, trans := ?_ }, hk⟩, hn⟩, σ, ?_, ?_, ?_⟩
  · intro p hp
    rw [len]
    exact ⟨(he _ hp).1, (he _ hp).2.1⟩
  · exact fun a hp => Nat.not_succ_le_self _ (prec a a hp)
  · exact fun a b c hab hbc => htr (a.val, b.val) hab (b.val, c.val) hbc rfl
  · intro u
    rw [← batch_size σ hl, completions, ← hσ]
    exact hcap _
  · simpa only [one] using prec
  · rw [hσ, List.sum_ofFn] at hsum
    simpa only [one] using hsum

/-! ### Certificate construction and size -/

private def unary (b : ℕ) : Bits := ((List.replicate b ([] : Bits)).map delimit).flatten

private def certificate (b : ℕ) (cs : List ℕ) : Bits :=
  delimit (unary b) ++ encodeSS cs cs.sum

private theorem verify_certificate {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {cs : List ℕ} (h : Valid i cs) : verify (x, certificate i.2.1 cs) = true := by
  have hb : decodeNat (firstFrame (afterFrame x)) = i.2.1 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).1
  have hu : frameCountEq (firstFrame (afterFrame x)) (unary i.2.1) = true := by
    rw [frameCountEq, unary, undelimitBlocks_flatten_delimit, hb]
    simp
  simp only [verify, hx, Option.isSome_some, certificate, firstFrame_delimit, afterFrame_delimit,
    Bool.and_eq_true, tests_iff hx hu, sumCheck_iff]
  exact ⟨⟨⟨trivial, hu⟩, cs, rfl⟩, h⟩

private theorem size_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {cs : List ℕ} (h : Valid i cs) :
    (certificate i.2.1 cs).length ≤ 8 * (x.length + 1) ^ 2 := by
  obtain ⟨_, ⟨_, hb⟩, _, len, _, _, hsum, _⟩ := h
  have jobs : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hk := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
  have hs : cs.sum.size ≤ x.length + 1 := by
    refine (Nat.size_le_size hsum).trans ?_
    rw [← show decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 from Option.some.inj hk,
      ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans
        ((length_afterFrame_le _).trans (length_afterFrame_le x))) 1)
  have hcs := (list_nat_encode_length_le cs (x.length + 1) fun _ hc =>
    (Nat.size_le_size (List.le_sum_of_mem hc)).trans hs).trans
      (Nat.mul_le_mul_right _ (len ▸ jobs : cs.length ≤ x.length))
  have hu (b : ℕ) : (unary b).length = b := by
    induction b with
    | zero => rfl
    | succ b ih => simp [unary, List.replicate_succ, length_delimit] at ih ⊢; omega
  have enc := sumEncoding cs cs.sum
  rw [certificate, enc, List.length_append, List.length_append, length_delimit, hu,
    length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

/-- **PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|ΣC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitPrecedenceParallelBatchingTotalCompletion_mem_NP :
    unitPrecedenceParallelBatchingTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unitPrecedenceParallelBatchingTotalCompletionDec, hx, verify]
  | some i =>
    simp only [unitPrecedenceParallelBatchingTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, h⟩ := complete hw hf
      exact ⟨certificate i.2.1 cs, by simpa using size_bound hx h, verify_certificate hx h⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, sumCheck_iff] at hv
      obtain ⟨⟨⟨-, hu⟩, cs, hy⟩, ht⟩ := hv
      rw [hy] at ht
      exact sound ((tests_iff hx hu cs).mp ht)

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingTotalCompletion
