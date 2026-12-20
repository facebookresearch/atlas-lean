/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Chain

/-!
# NP membership for two-processor no-wait flow-shop maximum lateness

The certificate gives each job a tag, its start, transfer and finish times, and both sides of
its lateness inequality. A simultaneous scan of the jobs and certificate checks the arithmetic.
A scan of adjacent rows enforces strictly increasing tags, so comparing all pairs by tag skips
only self-comparisons, even for identical jobs. The due date plus `y⁺` from the input pair
`(y⁺, y⁻)` bounds all five time fields in the certificate we construct.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := TwoProcessorNoWaitFlowShopMaximumLatenessInstance
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Triple × ℕ × ℕ

/-- Check the no-wait transfer, completion and lateness of one job. -/
private def timely (y : ℕ × ℕ) (job : Triple) (e : Entry) : Bool :=
  let (p, q, d) := job
  let (_, (s, t, f), l, r) := e
  decide (s + p = t) && decide (t + q = f) && decide (f + y.2 = l) &&
    decide (d + y.1 = r) && !decide (r < l)

/-- For unequal tags check both machines for non-overlap, independently of which job goes
first on each. Equal tags pass this check unconditionally. -/
private def compatible (a b : Entry) : Bool :=
  let (j, (s, t, f), _) := a
  let (k, (u, v, g), _) := b
  decide (j = k) || ((!decide (u < t) || !decide (s < v)) &&
    (!decide (v < f) || !decide (t < g)))

private def Valid (i : Instance) (es : List Entry) : Prop :=
  i.1.length = es.length ∧
  (∀ p ∈ i.1.zip es, timely i.2 p.1 p.2 = true) ∧
  (es.map Prod.fst).IsChain (· < ·) ∧
  ∀ a ∈ es, ∀ b ∈ es, compatible a b = true

private theorem sound {i : Instance} {es : List Entry} (h : Valid i es) :
    TwoProcessorNoWaitFlowShopMaximumLatenessFeasible i := by
  obtain ⟨hlen, htime, htags, hpair⟩ := h
  let row (j : Job i) := es.get (Fin.cast hlen j)
  have times (j : Job i) :
      (row j).2.1.1 + time₁ i j = (row j).2.1.2.1 ∧
      (row j).2.1.2.1 + time₂ i j = (row j).2.1.2.2 ∧
      (row j).2.1.2.2 + i.2.2 ≤ dueDate i j + i.2.1 := by
    have hj : j.val < (i.1.zip es).length := by simp [← hlen]
    have ht := htime _ (List.getElem_mem hj)
    rw [List.getElem_zip] at ht
    simp only [timely, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at ht
    obtain ⟨⟨⟨⟨hstart, hfinish⟩, hleft⟩, hright⟩, hle⟩ := ht
    exact ⟨hstart, hfinish, hleft.trans_le (hle.trans_eq hright.symm)⟩
  have ordered := List.pairwise_iff_get.mp (List.pairwise_map.mp htags.pairwise)
  have separate (j k : Job i) (hne : j ≠ k) := by
    have ht : (row j).1 ≠ (row k).1 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ne_of_lt (ordered (Fin.cast hlen j) (Fin.cast hlen k) hlt)
      · exact ne_of_gt (ordered (Fin.cast hlen k) (Fin.cast hlen j) hlt)
    have ha := hpair (row j) (List.get_mem _ _) (row k) (List.get_mem _ _)
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, ht, false_or, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at ha
    exact ha
  refine ⟨fun j => (row j).2.1.1, fun j => (row j).2.1.2.1, ?_, ?_,
    fun j => (times j).1.symm, fun j => ?_⟩
  · intro j k hne
    rw [(times j).1, (times k).1]
    exact (separate j k hne).1
  · intro j k hne
    rw [(times j).2.1, (times k).2.1]
    exact (separate j k hne).2
  · rw [(times j).2.1]
    exact (times j).2.2

private def record (i : Instance) (s t : Job i → ℕ) (j : Job i) : Entry :=
  let f := t j + time₂ i j
  (j.val, (s j, t j, f), f + i.2.2, dueDate i j + i.2.1)

private theorem complete {i : Instance} {s t : Job i → ℕ}
    (h₁ : ∀ j k, j ≠ k → s j + time₁ i j ≤ s k ∨ s k + time₁ i k ≤ s j)
    (h₂ : ∀ j k, j ≠ k → t j + time₂ i j ≤ t k ∨ t k + time₂ i k ≤ t j)
    (ht : ∀ j, t j = s j + time₁ i j)
    (hl : ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) :
    Valid i (List.ofFn (record i s t)) := by
  refine ⟨List.length_ofFn.symm, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip, List.getElem_ofFn]
    have hn' : n < i.1.length := by simpa using hn
    let j : Job i := ⟨n, hn'⟩
    change timely i.2 (i.1.get j) (record i s t j) = true
    unfold record time₂ dueDate
    simp only [timely, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, and_true]
    exact ⟨(ht j).symm, hl j⟩
  · apply List.Pairwise.isChain
    rw [List.pairwise_map, List.pairwise_ofFn]
    exact fun _ _ h => h
  · simp only [List.forall_mem_ofFn_iff]
    intro j k
    unfold record
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    by_cases h : j = k
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ⟨by rw [ht j, ht k]; exact h₁ j k h, h₂ j k h⟩

/-! ### Reading a certificate -/

private def two (x : List Bool) : ℕ × ℕ := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def three (x : List Bool) : Triple := (decodeNat (firstFrame x), two (afterFrame x))

private def entry (x : List Bool) : Entry :=
  (decodeNat (firstFrame x), three (firstFrame (afterFrame x)), two (afterFrame (afterFrame x)))

private theorem two_eq {x : List Bool} {p : ℕ × ℕ} (h : bitDecode x = some p) : two x = p := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj a) (Option.some.inj b)

private theorem three_eq {x : List Bool} {p : Triple} (h : bitDecode x = some p) : three x = p := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj a) (two_eq b)

private theorem entry_eq {x : List Bool} {e : Entry} (h : bitDecode x = some e) : entry x = e := by
  obtain ⟨a, b⟩ := decode_pair_fields h
  obtain ⟨c, d⟩ := decode_pair_fields b
  exact Prod.ext (Option.some.inj a) (Prod.ext (three_eq c) (two_eq d))

/-- Compare consecutive tags. Empty payloads mark the two ends and cannot encode entries. -/
private def nextTag (_c p q : List Bool) : Bool :=
  p.isEmpty || q.isEmpty || decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))

private theorem order_iff {w : List Bool} {es : List Entry} (hw : bitDecode w = some es) :
    all2 nextTag [] (delimit [] ++ w) (w ++ delimit []) = true ↔
      (es.map Prod.fst).IsChain (· < ·) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some es at hw
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have h := all2_frames nextTag [] ([] :: bs) (bs ++ [[]])
  simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_cons, List.length_append, List.length_nil,
    decide_true, Bool.true_and] at h
  rw [h]
  have aux {xs : List (List Bool)} {ys : List Entry}
      (hxy : List.Forall₂ (fun x y => bitDecode x = some y) xs ys) (p : List Bool) (e : Entry)
      (hp : bitDecode p = some e) :
      (((p :: xs).zip (xs ++ [[]])).all fun z => nextTag [] z.1 z.2) = true ↔
        (e.1 :: ys.map Prod.fst).IsChain (· < ·) := by
    induction hxy generalizing p e with
    | nil => simp [nextTag]
    | @cons x y xs ys hxy _ ih =>
      have np : p ≠ [] := by rintro rfl; contradiction
      have nx : x ≠ [] := by rintro rfl; contradiction
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        List.map_cons, List.isChain_cons_cons, ih x y hxy]
      have ep : decodeNat (firstFrame p) = e.1 := congrArg Prod.fst (entry_eq hp)
      have ex : decodeNat (firstFrame x) = y.1 := congrArg Prod.fst (entry_eq hxy)
      simp [nextTag, np, nx, ep, ex]
  cases List.mapM_eq_some_iff_forall₂.mp he with
  | nil => simp [nextTag]
  | @cons x y xs ys hxy hrest =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, List.map_cons,
      show nextTag [] [] x = true from rfl, Bool.true_and]
    exact aux hrest x y hxy

private def matchesJob (c p q : List Bool) := timely (two c) (three p) (entry q)

private def pairTest (p q : List Bool) := compatible (entry p) (entry q)

private def verify (q : List Bool × List Bool) : Bool :=
  let (x, w) := q
  (bitDecode (α := Instance) x).isSome && (bitDecode (α := List Entry) w).isSome &&
    all2 matchesJob (afterFrame x) (firstFrame x) w &&
    all2 nextTag [] (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun ws p => allF pairTest p ws) w w

private theorem verify_iff {x w : List Bool} {i : Instance} {es : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some es) :
    verify (x, w) = true ↔ Valid i es := by
  obtain ⟨hjobs, hy⟩ := decode_pair_fields hx
  have hrows := all2_decode (P := matchesJob) (Q := timely i.2) (c := afterFrame x)
    hjobs hw (fun p q a b hp hq => by rw [matchesJob, two_eq hy, three_eq hp, entry_eq hq])
  have hpairs : allF (fun ws p => allF pairTest p ws) w w =
      es.all (fun a => es.all (compatible a)) := by
    apply allF_decode hw
    intro p a ha
    exact allF_decode hw fun q b hb => by rw [pairTest, entry_eq ha, entry_eq hb]
  simp only [verify, hx, hw, Option.isSome_some, hrows, hpairs, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, order_iff hw, Valid, true_and, and_assoc]

/-! ### Polynomial time on the bit strings -/

/-- Use the two-item SUBSET-SUM verifier with both items selected. Normalisation matters
because the numeric fields in a successfully decoded instance need not be canonical. -/
private theorem sumTest {a b t : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (ht : IsPolyTime t) :
    IsPolyTime fun z => decide (decodeNat (a z) + decodeNat (b z) = decodeNat (t z)) := by
  have canon {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun z => encodeNat (decodeNat (f z)) := by
    simp_rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have inst : IsPolyTime fun z => Cslib.Complexity.Karp.encodeSS
      [decodeNat (a z), decodeNat (b z)] (decodeNat (t z)) := by
    simp only [Cslib.Complexity.Karp.encodeSS, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact polyPack (canon ht) (polyPack (canon ha) ((canon hb).comp polyDelimit))
  convert (polyPair inst (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
    using 2 with z
  rw [Bool.eq_iff_iff, Function.comp_apply, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyJob : IsPolyTime fun z => matchesJob (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have job := polyAfterFrame.comp polyFirstFrame
  have row := polyAfterFrame.comp polyAfterFrame
  have times := (row.comp polyAfterFrame).comp polyFirstFrame
  have sums := (row.comp polyAfterFrame).comp polyAfterFrame
  have s := times.comp polyFirstFrame
  have t := (times.comp polyAfterFrame).comp polyFirstFrame
  have f := (times.comp polyAfterFrame).comp polyAfterFrame
  have l := sums.comp polyFirstFrame
  have r := sums.comp polyAfterFrame
  have h₁ := sumTest s (job.comp polyFirstFrame) t
  have h₂ := sumTest t ((job.comp polyAfterFrame).comp polyFirstFrame) f
  have h₃ := sumTest f (polyFirstFrame.comp polyAfterFrame) l
  have h₄ := sumTest ((job.comp polyAfterFrame).comp polyAfterFrame)
    (polyFirstFrame.comp polyFirstFrame) r
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄)
    (polyNotB (polyNatLt r l))

private theorem polyPairTest : IsPolyTime fun z => pairTest (firstFrame z) (afterFrame z) := by
  have a := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have b := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have s := a.comp polyFirstFrame
  have t := (a.comp polyAfterFrame).comp polyFirstFrame
  have f := (a.comp polyAfterFrame).comp polyAfterFrame
  have u := b.comp polyFirstFrame
  have v := (b.comp polyAfterFrame).comp polyFirstFrame
  have g := (b.comp polyAfterFrame).comp polyAfterFrame
  have same := polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)
  have h₁ := combine Bool.or (polyNotB (polyNatLt u t)) (polyNotB (polyNatLt s v))
  have h₂ := combine Bool.or (polyNotB (polyNatLt v f)) (polyNotB (polyNatLt t g))
  exact combine Bool.or same (combine Bool.and h₁ h₂)

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have twoD := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have threeD := polyDecodable_prod polyDecodable_nat twoD
  have inputD := polyDecodable_prod (polyDecodable_list threeD) twoD
  have certD := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod threeD twoD))
  have dec := combine Bool.and (inputD _ x) (certD _ w)
  have jobs := polyAll2 (P := matchesJob) polyJob (x.comp polyAfterFrame) (x.comp polyFirstFrame) w
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have adj := polyAll2 (P := nextTag)
    (combine Bool.or (combine Bool.or (a.comp polyIsEmpty) (b.comp polyIsEmpty))
      (polyNatLt (a.comp polyFirstFrame) (b.comp polyFirstFrame)))
    (polyConst []) (polyPack (polyConst []) w) (polyAppend w (polyConst (delimit [])))
  have pairs := polyAllF (P := fun ws p => allF pairTest p ws)
    (polyAllF (P := pairTest) polyPairTest polyAfterFrame polyFirstFrame) w w
  apply polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and dec jobs) adj) pairs)
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [verify, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Certificate length -/

/-- The due date plus `y⁺` needs at most the input length plus two bits, allowing one extra
bit for normalising each operand and one for the carry. -/
private theorem deadlineSize {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (j : Job i) : (dueDate i j + i.2.1).size ≤ x.length + 2 := by
  have size (u : List Bool) : (decodeNat u).size ≤ u.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le u
  obtain ⟨hjobs, hy⟩ := decode_pair_fields hx
  have hsum := sum_le_of_decode (fun p : Triple => p.2.2.size - 1) (by
    intro u p hu
    rw [← three_eq hu]
    have h := size (afterFrame (afterFrame u))
    have h₁ := length_afterFrame_le u
    have h₂ := length_afterFrame_le (afterFrame u)
    simp only [three, two]
    omega) hjobs
  have hd : (dueDate i j).size - 1 ≤ (firstFrame x).length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : Triple => p.2.2.size - 1)
      (List.get_mem _ j))).trans hsum
  have hpos : i.2.1.size ≤ (firstFrame (afterFrame x)).length + 1 := by
    rw [← two_eq hy]
    exact size _
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have a : dueDate i j < 2 ^ (x.length + 1) := Nat.size_le.mp (by omega)
  have b : i.2.1 < 2 ^ (x.length + 1) := Nat.size_le.mp (by omega)
  rw [Nat.size_le, pow_succ]
  omega

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {s t : Job i → ℕ} (ht : ∀ j, t j = s j + time₁ i j)
    (hl : ∀ j, t j + time₂ i j + i.2.2 ≤ dueDate i j + i.2.1) :
    (bitEncode (List.ofFn (record i s t))).length ≤ x.length * (30 * x.length + 75) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have row (j : Job i) : (delimit (bitEncode (record i s t j))).length ≤ 30 * x.length + 75 := by
    let f := t j + time₂ i j
    let l := f + i.2.2
    let r := dueDate i j + i.2.1
    have hr : r.size ≤ x.length + 2 := deadlineSize hx j
    have hst : s j ≤ t j := by rw [ht]; omega
    have htf : t j ≤ f := Nat.le_add_right _ _
    have hfl : f ≤ l := Nat.le_add_right _ _
    have hb : l.size ≤ r.size := Nat.size_le_size (hl j)
    have hf := (Nat.size_le_size hfl).trans hb
    have hu := (Nat.size_le_size htf).trans hf
    have hs := (Nat.size_le_size hst).trans hu
    have hj : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
    change (delimit (delimit (bitEncode j.val) ++ (delimit (delimit (bitEncode (s j)) ++
      bitEncode (t j, f)) ++ bitEncode (l, r)))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have total (es : List Entry) (h : ∀ e ∈ es, (delimit (bitEncode e)).length ≤ 30 * x.length + 75) :
      (bitEncode es).length ≤ es.length * (30 * x.length + 75) := by
    induction es with
    | nil => exact Nat.zero_le _
    | cons e es ih =>
      change (delimit (bitEncode e) ++ bitEncode es).length ≤ _
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ (30 * x.length + 75)]
      exact Nat.add_le_add (h e List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  refine (total _ (List.forall_mem_ofFn_iff.mpr row)).trans (Nat.mul_le_mul_right _ ?_)
  simpa using hn

/-- **TWO-PROCESSOR NO-WAIT FLOW-SHOP MAXIMUM LATENESS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitFlowShopMaximumLateness_mem_NP :
    twoProcessorNoWaitFlowShopMaximumLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 30 * Polynomial.X + Polynomial.C 75), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, hx, verify]
  | some i =>
    simp only [twoProcessorNoWaitFlowShopMaximumLatenessDec, hx, decide_eq_true_eq, WellFormed,
      true_and]
    constructor
    · rintro ⟨s, t, h₁, h₂, ht, hl⟩
      refine ⟨bitEncode (List.ofFn (record i s t)), ?_, ?_⟩
      · simpa using short hx ht hl
      · exact (verify_iff hx (bitDecode_bitEncode _)).mpr (complete h₁ h₂ ht hl)
    · rintro ⟨w, -, hw⟩
      cases he : bitDecode (α := List Entry) w with
      | none => simp [verify, he] at hw
      | some es => exact sound ((verify_iff hx he).mp hw)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
