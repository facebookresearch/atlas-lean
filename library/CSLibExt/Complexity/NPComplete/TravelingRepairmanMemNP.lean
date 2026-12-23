/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingRepairmanDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Subperm

/-!
# Traveling repairman belongs to NP

The certificate gives the route and a table of arrival times indexed by location. Consecutive
locations check each other's times by one binary addition. Summing the table then gives total
latency, since the route is a permutation. The verifier checks this permutation before using the
route itself to enumerate triples for the triangle inequality: it never loops up to an unchecked
binary input. The first field of the PARTITION reduction computes sums, even on noncanonical
encodings of the summands.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List ℕ × List ℕ

/-! ### Arrival times -/

private def Arrivals (i : TravelingRepairmanInstance) (r : List ℕ) (f : ℕ → ℕ) : Prop :=
  r.IsChain fun a b => f b = f a + dist i a b

private theorem exists_arrivals (i : TravelingRepairmanInstance) (a t : ℕ) (r : List ℕ)
    (h : (a :: r).Nodup) : ∃ f, f a = t ∧ Arrivals i (a :: r) f := by
  induction r generalizing a t with
  | nil => exact ⟨fun _ => t, rfl, .singleton _⟩
  | cons b r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp h
    obtain ⟨f, hb, hf⟩ := ih b (t + dist i a b) hr
    let g := fun x => if x = a then t else f x
    have hg (x) (hx : x ∈ b :: r) : g x = f x := ite_eq_right (by rintro rfl; contradiction)
    have hga : g a = t := ite_eq_left rfl
    refine ⟨g, hga, List.IsChain.cons_cons ?_ ?_⟩
    · rw [hg b (by simp), hga, hb]
    · exact List.IsChain.imp_of_mem_imp (fun x y hx hy hxy => by rw [hg x hx, hg y hy, hxy]) hf

private theorem latency_cons (i : TravelingRepairmanInstance) (a b : ℕ) (r : List ℕ) :
    totalLatency i (a :: b :: r) = (b :: r).length * dist i a b + totalLatency i (b :: r) := by
  have step (k : ℕ) : routeLength i ((a :: b :: r).take (k + 1 + 1)) =
      dist i a b + routeLength i ((b :: r).take (k + 1)) := by
    simp [routeLength]
  unfold totalLatency
  rw [List.length_cons, Finset.sum_range_succ', show (0 + 1 : ℕ) = 1 from rfl]
  simp only [step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  simp [routeLength]

private theorem arrival_sum {i : TravelingRepairmanInstance} {f : ℕ → ℕ} {a : ℕ} {r : List ℕ}
    (h : Arrivals i (a :: r) f) : ((a :: r).map f).sum =
      (a :: r).length * f a + totalLatency i (a :: r) := by
  induction r generalizing a with
  | nil => simp [totalLatency, routeLength]
  | cons b r ih =>
    obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hr, latency_cons, hab]
    simp only [List.length_cons, Nat.add_mul, Nat.mul_add, one_mul]
    omega

private def ValidTimes (i : TravelingRepairmanInstance) (r ts : List ℕ) : Prop :=
  ts.length = i.1 ∧ ts.getD i.2.2.1 0 = 0 ∧ Arrivals i r (fun a => ts.getD a 0) ∧
    ts.sum ≤ i.2.2.2

private theorem validTimes_iff {i : TravelingRepairmanInstance} {r : List ℕ}
    (hp : r.Perm (List.range i.1)) (hs : r.head? = some i.2.2.1) :
    (∃ ts, ValidTimes i r ts) ↔ totalLatency i r ≤ i.2.2.2 := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  have lt (a) (ha : a ∈ i.2.2.1 :: l) := List.mem_range.mp (hp.mem_iff.mp ha)
  have sum (f : ℕ → ℕ) (hz : f i.2.2.1 = 0) (hf : Arrivals i (i.2.2.1 :: l) f) :
      ((List.range i.1).map f).sum = totalLatency i (i.2.2.1 :: l) := by
    rw [← (hp.map f).sum_eq, arrival_sum hf, hz, Nat.mul_zero, zero_add]
  constructor
  · rintro ⟨ts, hlen, hz, hf, hk⟩
    have he : (List.range i.1).map (fun a => ts.getD a 0) = ts := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k _ hk
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hk]
    rw [← sum _ hz hf, he]
    exact hk
  · intro hk
    obtain ⟨f, hz, hf⟩ := exists_arrivals i _ 0 _ (hp.nodup_iff.mpr List.nodup_range)
    let ts := (List.range i.1).map f
    have he (a) (ha : a ∈ i.2.2.1 :: l) : ts.getD a 0 = f a := by
      rw [List.getD_eq_getElem _ _ (by simpa [ts] using lt a ha)]
      simp [ts]
    refine ⟨ts, by simp [ts], (he _ (by simp)).trans hz, ?_, (sum f hz hf).le.trans hk⟩
    exact List.IsChain.imp_of_mem_imp (fun x y hx hy hxy => by
      simp only [he x hx, he y hy, hxy]) hf

/-! ### Arithmetic and iteration on raw frames -/

private theorem sum_field {x : Bits} {ns : List ℕ} (h : bitDecode x = some ns) :
    decodeNat (firstFrame (Partition.reduceToSubsetSum x)) = ns.sum := by
  rw [Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private def plus (a b : Bits) : Bits :=
  firstFrame (Partition.reduceToSubsetSum (delimit a ++ delimit b))

private theorem plus_eq (a b : Bits) : decodeNat (plus a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (α := List ℕ) (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] := by
    simpa [decode_list_nat] using congrArg (Option.map (List.map decodeNat))
      (undelimitBlocks_flatten_delimit [a, b])
  simpa [plus] using sum_field h

private theorem polyPlus {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => plus (a s) (b s) :=
  ((polyPack ha (hb.comp polyDelimit)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

/-- If a bit string decodes to a list and the empty string decodes to `d`, reading the frame
at any binary index decodes to the corresponding list entry, or `d` out of bounds. -/
public theorem lookup_decode {α : Type} [BitstringEncoding α] {xs : Bits} {as : List α}
    {d : α} (h : bitDecode xs = some as) (hd : bitDecode [] = some d) (j : Bits) :
    bitDecode (frameAt j xs) = some (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  rw [List.getD_eq_default _ _ (not_lt.mp hj)]
  have hl := frameLt_decode h j
  rw [decide_eq_false hj] at hl
  cases hb : undelimitBlocks xs with
  | none => simpa [frameAt, hb] using hd
  | some bs =>
    simp only [frameLt, hb, decide_eq_false_iff_not, not_lt] at hl
    simpa [frameAt, hb, List.getElem?_eq_none hl] using hd

private def every (r : Bits) (P : Bits → Bool) := allF (fun _ => P) [] r

private theorem every_iff {r : Bits} {rs : List ℕ} {P : Bits → Bool} {Q : ℕ → Prop}
    (h : bitDecode r = some rs) (hp : ∀ a, P a = true ↔ Q (decodeNat a)) :
    every r P = true ↔ ∀ a ∈ rs, Q a := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [every, allF, hb, hp]

private theorem polyEvery {r : Bits → Bits} {P : Bits → Bits → Bool} (hr : IsPolyTime r)
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => every (r s) (P s) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  convert polyAllF (P := P) hp hid hr using 2 with s
  unfold every allF
  cases undelimitBlocks (r s) <;> rfl

/-! ### Checking the permutation and the metric -/

private def has (r a : Bits) := anyF (fun x y => decide (decodeNat x = decodeNat y)) a r

private theorem has_iff {r : Bits} {rs : List ℕ} (h : bitDecode r = some rs) (a : Bits) :
    has r a = true ↔ decodeNat a ∈ rs := by
  unfold has
  rw [anyF_decode (Q := fun b => decide (decodeNat a = b)) h
    (fun _ _ hb => by rw [show decodeNat _ = _ from Option.some.inj hb])]
  simp

-- A list of length n covering zero and closed under successors below n covers the whole range.
private def permutation (n r : Bits) :=
  frameCountEq n r && has r [] && every r fun a =>
    !decide (decodeNat (plus a [true]) < decodeNat n) || has r (plus a [true])

private theorem permutation_iff {n r : Bits} {rs : List ℕ} (hr : bitDecode r = some rs)
    (hn : 0 < decodeNat n) : permutation n r = true ↔ rs.Perm (List.range (decodeNat n)) := by
  unfold permutation
  rw [Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hr, decide_eq_true_eq, has_iff hr,
    every_iff (Q := fun a => a + 1 < decodeNat n → a + 1 ∈ rs) hr (fun a => by
      simp [has_iff hr, plus_eq, show decodeNat [true] = 1 from rfl, imp_iff_not_or])]
  change (rs.length = decodeNat n ∧ 0 ∈ rs) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨hl, hz⟩, hc⟩
    have sub : List.range (decodeNat n) ⊆ rs := by
      intro a ha
      replace ha := List.mem_range.mp ha
      induction a with
      | zero => exact hz
      | succ a ih => exact hc a (ih (by omega)) ha
    exact ((List.subperm_of_subset List.nodup_range sub).perm_of_length_le (by simp [hl])).symm
  · intro hp
    exact ⟨⟨hp.length_eq.trans List.length_range, hp.mem_iff.mpr (List.mem_range.mpr hn)⟩,
      fun _ _ h => hp.mem_iff.mpr (List.mem_range.mpr h)⟩

private theorem polyPermutation {n r : Bits → Bits} (hn : IsPolyTime n) (hr : IsPolyTime r) :
    IsPolyTime fun s => permutation (n s) (r s) := by
  have hhas : IsPolyTime fun s => decide (decodeNat (firstFrame s) = decodeNat (afterFrame s)) :=
    polyNatEq polyFirstFrame polyAfterFrame
  have hnext := polyPlus polyAfterFrame (polyConst [true])
  unfold permutation has
  refine combine Bool.and (combine Bool.and (polyFrameCountEq hn hr)
    (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b)) hhas (polyConst []) hr)) ?_
  apply polyEvery hr
  exact combine Bool.or (polyNotB (polyNatLt hnext (polyFirstFrame.comp hn)))
    (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b)) hhas hnext
      (polyFirstFrame.comp hr))

private def entry (m a b : Bits) := frameAt b (frameAt a m)

private theorem entry_eq {i : TravelingRepairmanInstance} {m : Bits} (hm : bitDecode m = some i.2.1)
    (a b : Bits) : decodeNat (entry m a b) = dist i (decodeNat a) (decodeNat b) :=
  Option.some.inj (lookup_decode (lookup_decode hm (d := []) rfl a) (d := 0) rfl b)

private def metric (m r : Bits) :=
  (every r fun a => decide (decodeNat (entry m a a) = decodeNat [])) &&
  (every r fun a => every r fun b => decide (decodeNat (entry m a b) = decodeNat (entry m b a))) &&
  (every r fun a => every r fun b => every r fun c =>
    !decide (decodeNat (plus (entry m a b) (entry m b c)) < decodeNat (entry m a c)))

private theorem metric_iff {i : TravelingRepairmanInstance} {m r : Bits} {rs : List ℕ}
    (hm : bitDecode m = some i.2.1) (hr : bitDecode r = some rs) (hp : rs.Perm (List.range i.1)) :
    metric m r = true ↔ (∀ a < i.1, dist i a a = 0) ∧
      (∀ a < i.1, ∀ b < i.1, dist i a b = dist i b a) ∧
      ∀ a < i.1, ∀ b < i.1, ∀ c < i.1, dist i a c ≤ dist i a b + dist i b c := by
  have loop {P : Bits → Bool} {Q : ℕ → Prop} (h : ∀ a, P a = true ↔ Q (decodeNat a)) :
      every r P = true ↔ ∀ a < i.1, Q a := by
    rw [every_iff hr h]
    simp only [hp.mem_iff, List.mem_range]
  simp only [metric, Bool.and_eq_true, and_assoc]
  refine and_congr (loop fun a => ?_) (and_congr (loop fun a => loop fun b => ?_)
    (loop fun a => loop fun b => loop fun c => ?_))
  · rw [decide_eq_true_eq, entry_eq (i := i) hm]; rfl
  · simp only [decide_eq_true_eq, entry_eq (i := i) hm]
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, plus_eq, entry_eq (i := i) hm]

private theorem polyMetric {m r : Bits → Bits} (hm : IsPolyTime m) (hr : IsPolyTime r) :
    IsPolyTime fun s => metric (m s) (r s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have m₁ := f.comp hm
  have m₂ := f.comp m₁
  have m₃ := f.comp m₂
  have r₁ := f.comp hr
  have r₂ := f.comp r₁
  have b := f.comp a
  have c := f.comp b
  unfold metric
  refine combine Bool.and (combine Bool.and ?_ ?_) ?_
  · apply polyEvery hr
    exact polyNatEq (polyFrameAt a (polyFrameAt a m₁)) (polyConst [])
  · apply polyEvery hr
    apply polyEvery r₁
    exact polyNatEq (polyFrameAt a (polyFrameAt b m₂)) (polyFrameAt b (polyFrameAt a m₂))
  · apply polyEvery hr
    apply polyEvery r₁
    apply polyEvery r₂
    exact polyNotB (polyNatLt (polyPlus (polyFrameAt b (polyFrameAt c m₃))
      (polyFrameAt a (polyFrameAt b m₃))) (polyFrameAt a (polyFrameAt c m₃)))

/-! ### Checking the arrival table -/

-- The final location is paired with the out-of-range sentinel n, not the starting location.
private def link (m t n a b : Bits) : Bool :=
  decide (decodeNat b = decodeNat n) ||
    decide (decodeNat (frameAt b t) = decodeNat (plus (frameAt a t) (entry m a b)))

private def pathCheck (n m s r t : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat s) &&
    all2 (fun _ => link m t n) [] r (afterFrame r ++ delimit n)

private theorem links_iff {i : TravelingRepairmanInstance} {m t n : Bits} {ts : List ℕ}
    (hm : bitDecode m = some i.2.1) (ht : bitDecode t = some ts) (hn : decodeNat n = i.1)
    (a : Bits) (bs : List Bits) (hb : ∀ b ∈ bs, decodeNat b < i.1) :
    (((a :: bs).zip (bs ++ [n])).all fun p => link m t n p.1 p.2) = true ↔
      Arrivals i ((a :: bs).map decodeNat) (fun x => ts.getD x 0) := by
  have get (x) : decodeNat (frameAt x t) = ts.getD (decodeNat x) 0 :=
    Option.some.inj (lookup_decode ht (d := 0) rfl x)
  induction bs generalizing a with
  | nil => simp [Arrivals, link]
  | cons b bs ih =>
    have hne := (hb b (by simp)).ne
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    simp only [Arrivals, List.map_cons, List.isChain_cons_cons]
    refine and_congr ?_ (ih b (fun x hx => hb x (List.mem_cons_of_mem _ hx)))
    simp only [link, Bool.or_eq_true, decide_eq_true_eq, hn, hne, false_or, get, plus_eq,
      entry_eq (i := i) hm]

private theorem pathCheck_iff {i : TravelingRepairmanInstance} {n m s r t : Bits}
    {rs ts : List ℕ} (hn : decodeNat n = i.1) (hm : bitDecode m = some i.2.1)
    (hs : decodeNat s = i.2.2.1) (hr : bitDecode r = some rs) (ht : bitDecode t = some ts)
    (hp : rs.Perm (List.range i.1)) :
    pathCheck n m s r t = true ↔
      rs.head? = some i.2.2.1 ∧ Arrivals i rs (fun x => ts.getD x 0) := by
  rw [decode_list_nat] at hr
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [blocks_decode_sound hb]
  cases bs with
  | nil =>
    have he : all2 (fun _ => link m t n) [] [] (delimit n) = false := by
      simpa using all2_frames (fun _ => link m t n) [] [] [n]
    simp [pathCheck, he]
  | cons a bs =>
    have lt (b) (h : b ∈ bs) : decodeNat b < i.1 :=
      List.mem_range.mp (hp.mem_iff.mp (List.mem_map_of_mem (by simp [h])))
    have ha : afterFrame ((a :: bs).map delimit).flatten = (bs.map delimit).flatten := by simp
    have hf : firstFrame ((a :: bs).map delimit).flatten = a := by simp
    unfold pathCheck
    rw [ha, hf, show (bs.map delimit).flatten ++ delimit n = ((bs ++ [n]).map delimit).flatten
      by simp, all2_frames]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_append,
      List.length_nil, hs, List.map_cons, List.head?_cons, Option.some.injEq, true_and,
      links_iff (i := i) hm ht hn a bs lt]

private theorem polyPathCheck {n m s r t : Bits → Bits} (hn : IsPolyTime n) (hm : IsPolyTime m)
    (hs : IsPolyTime s) (hr : IsPolyTime r) (ht : IsPolyTime t) :
    IsPolyTime fun x => pathCheck (n x) (m x) (s x) (r x) (t x) := by
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have f := polyFirstFrame
  have a := polyAfterFrame.comp f
  have b := polyAfterFrame.comp polyAfterFrame
  have hlink : IsPolyTime fun x => link (m (firstFrame x)) (t (firstFrame x)) (n (firstFrame x))
      (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) :=
    combine Bool.or (polyNatEq b (f.comp hn)) (polyNatEq (polyFrameAt b (f.comp ht))
      (polyPlus (polyFrameAt a (f.comp ht)) (polyFrameAt b (polyFrameAt a (f.comp hm)))))
  unfold pathCheck
  refine combine Bool.and (polyNatEq (hr.comp f) hs) ?_
  convert polyAll2 (P := fun x => link (m x) (t x) (n x)) hlink hid hr
    (polyAppend (hr.comp polyAfterFrame) (hn.comp polyDelimit)) using 2 with x
  unfold all2
  cases undelimitBlocks (r x) <;> rfl

/-! ### The full verifier -/

private def check (n m s k r t : Bits) : Bool :=
  decide (decodeNat s < decodeNat n) && permutation n r && frameCountEq n m &&
    allF frameCountEq n m && metric m r && pathCheck n m s r t && frameCountEq n t &&
    decide (decodeNat (frameAt s t) = decodeNat []) &&
    !decide (decodeNat k < decodeNat (firstFrame (Partition.reduceToSubsetSum t)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TravelingRepairmanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1))
      (firstFrame (afterFrame (afterFrame q.1))) (afterFrame (afterFrame (afterFrame q.1)))
      (firstFrame q.2) (afterFrame q.2)

private theorem check_iff {i : TravelingRepairmanInstance} {n m s k r t : Bits} {rs ts : List ℕ}
    (hn : decodeNat n = i.1) (hm : bitDecode m = some i.2.1) (hs : decodeNat s = i.2.2.1)
    (hk : decodeNat k = i.2.2.2) (hr : bitDecode r = some rs) (ht : bitDecode t = some ts) :
    check n m s k r t = true ↔ WellFormed i ∧ rs.Perm (List.range i.1) ∧
      rs.head? = some i.2.2.1 ∧ ValidTimes i rs ts := by
  have rows : allF frameCountEq n m = true ↔ ∀ row ∈ i.2.1, row.length = i.1 := by
    rw [allF_decode (Q := fun row => decide (row.length = decodeNat n)) hm
      (fun _ _ h => frameCountEq_decode h n)]
    simp [hn]
  have hz : decodeNat (frameAt s t) = ts.getD i.2.2.1 0 := by
    rw [← hs]
    exact Option.some.inj (lookup_decode ht (d := 0) rfl s)
  simp only [check, Bool.and_eq_true, frameCountEq_decode hm, frameCountEq_decode ht,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq, sum_field ht,
    rows, hz, hs, hn, hk, show decodeNat [] = 0 from rfl, WellFormed, ValidTimes]
  by_cases h : i.2.2.1 < i.1
  · have perm := permutation_iff hr (show 0 < decodeNat n by rw [hn]; omega)
    rw [hn] at perm
    rw [perm]
    by_cases hp : rs.Perm (List.range i.1)
    · rw [metric_iff (i := i) hm hr hp, pathCheck_iff (i := i) hn hm hs hr ht hp]
      tauto
    · simp [hp]
  · simp [h]

private theorem verify_iff {x w : Bits} {i : TravelingRepairmanInstance} {rs ts : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (rs, ts)) :
    verify (x, w) = true ↔ WellFormed i ∧ rs.Perm (List.range i.1) ∧
      rs.head? = some i.2.2.1 ∧ ValidTimes i rs ts := by
  obtain ⟨n, m, s, k⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hm, hsk⟩ := decode_pair_fields hrest
  obtain ⟨hs, hk⟩ := decode_pair_fields hsk
  obtain ⟨hr, ht⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  exact check_iff (i := (n, m, s, k)) (Option.some.inj hn) hm (Option.some.inj hs)
    (Option.some.inj hk) hr ht

private theorem polyCheck {n m s k r t : Bits → Bits} (hn : IsPolyTime n) (hm : IsPolyTime m)
    (hs : IsPolyTime s) (hk : IsPolyTime k) (hr : IsPolyTime r) (ht : IsPolyTime t) :
    IsPolyTime fun x => check (n x) (m x) (s x) (k x) (r x) (t x) := by
  have hstart := combine Bool.and (polyNatLt hs hn) (polyPermutation hn hr)
  have hrows := polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hm
  have hshape := combine Bool.and (combine Bool.and hstart (polyFrameCountEq hn hm)) hrows
  have hpath := combine Bool.and (combine Bool.and hshape (polyMetric hm hr))
    (polyPathCheck hn hm hs hr ht)
  have htimes := combine Bool.and (combine Bool.and hpath (polyFrameCountEq hn ht))
    (polyNatEq (polyFrameAt hs ht) (polyConst []))
  have hsum := (ht.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame
  exact combine Bool.and htimes (polyNotB (polyNatLt hk hsum))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have xs := x.comp polyAfterFrame
  have sk := xs.comp polyAfterFrame
  have nums := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable TravelingRepairmanInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list nums) (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  have fields := combine Bool.and (inst _ x) (polyDecodable_prod nums nums _ w)
  have allChecks := polyCheck (x.comp polyFirstFrame) (xs.comp polyFirstFrame)
    (sk.comp polyFirstFrame) (sk.comp polyAfterFrame) (w.comp polyFirstFrame)
    (w.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and fields allChecks) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [verify, Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Certificate length and membership -/

-- The matrix pays for the number of locations. Every arrival time is at most the binary bound,
-- whose decoded size can exceed the length of its payload by one bit.
private theorem certificate_length {x : Bits} {i : TravelingRepairmanInstance} {r ts : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hp : r.Perm (List.range i.1))
    (ht : ValidTimes i r ts) : (bitEncode (r, ts)).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le (a := i.1) (bs := i.2.1)
    (c := i.2.2) hx
  have hk : i.2.2.2.size ≤ x.length + 1 := by
    have h := (decode_pair_fields (a := i.1) (b := i.2) hx).2
    have h' := (decode_pair_fields (a := i.2.1) (b := i.2.2) h).2
    have h'' := (decode_pair_fields (a := i.2.2.1) (b := i.2.2.2) h').2
    have he : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 := Option.some.inj h''
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans
        ((length_afterFrame_le _).trans (length_afterFrame_le x))) 1)
  have hr := bounded_nat_list_encode_length_le r x.length
    ((hp.length_eq.trans List.length_range).le.trans hn)
    (fun _ ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn)
  have ht' := list_nat_encode_length_le ts (x.length + 1) fun _ ha =>
    (Nat.size_le_size ((List.le_sum_of_mem ha).trans ht.2.2.2)).trans hk
  have hb := ht'.trans (Nat.mul_le_mul_right _ (ht.1.le.trans hn))
  change (delimit (bitEncode r) ++ bitEncode ts).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem travelingRepairman_mem_NP :
    travelingRepairmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TravelingRepairmanInstance) x with
  | none => simp [travelingRepairmanDec, hx, verify]
  | some i =>
    simp only [travelingRepairmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, r, hp, hs, hk⟩
      obtain ⟨ts, ht⟩ := (validTimes_iff hp hs).mpr hk
      refine ⟨bitEncode (r, ts), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hw, hp, hs, ht⟩⟩
      simpa using certificate_length hx hw hp ht
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some p =>
        obtain ⟨r, ts⟩ := p
        obtain ⟨hi, hp, hs, ht⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, r, hp, hs, (validTimes_iff hp hs).mp ⟨ts, ht⟩⟩

end MetaMathlibExt.Complexity.NPComplete.TravelingRepairman
