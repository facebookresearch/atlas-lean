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
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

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

/-! ### Checking the permutation and the metric -/

-- A list of length n covering zero and closed under successors below n covers the whole range.
private def permutation (n : ℕ) (r : List ℕ) : Bool :=
  decide (r.length = n) && decide (0 ∈ r) && r.all fun a => decide (a + 1 < n → a + 1 ∈ r)

private theorem permutation_iff {n : ℕ} {r : List ℕ} (hn : 0 < n) :
    permutation n r = true ↔ r.Perm (List.range n) := by
  simp only [permutation, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hl, hz⟩, hc⟩
    have sub : List.range n ⊆ r := by
      intro a ha
      replace ha := List.mem_range.mp ha
      induction a with
      | zero => exact hz
      | succ a ih => exact hc a (ih (by omega)) ha
    exact ((List.subperm_of_subset List.nodup_range sub).perm_of_length_le (by simp [hl])).symm
  · intro hp
    exact ⟨⟨hp.length_eq.trans List.length_range, hp.mem_iff.mpr (List.mem_range.mpr hn)⟩,
      fun _ _ h => hp.mem_iff.mpr (List.mem_range.mpr h)⟩

private def metric (i : TravelingRepairmanInstance) (r : List ℕ) : Bool :=
  (r.all fun a => decide (dist i a a = 0)) &&
  (r.all fun a => r.all fun b => decide (dist i a b = dist i b a)) &&
  (r.all fun a => r.all fun b => r.all fun c => decide (dist i a c ≤ dist i a b + dist i b c))

private theorem metric_iff {i : TravelingRepairmanInstance} {r : List ℕ}
    (hp : r.Perm (List.range i.1)) :
    metric i r = true ↔ (∀ a < i.1, dist i a a = 0) ∧
      (∀ a < i.1, ∀ b < i.1, dist i a b = dist i b a) ∧
      ∀ a < i.1, ∀ b < i.1, ∀ c < i.1, dist i a c ≤ dist i a b + dist i b c := by
  simp only [metric, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hp.mem_iff,
    List.mem_range, and_assoc]

/-! ### Checking the arrival table -/

-- The final location is paired with the out-of-range sentinel n, not the starting location.
private def link (i : TravelingRepairmanInstance) (ts : List ℕ) (a b : ℕ) : Bool :=
  decide (b = i.1) || decide (ts.getD b 0 = ts.getD a 0 + dist i a b)

private def pathCheck (i : TravelingRepairmanInstance) (r ts : List ℕ) : Bool :=
  let next := r.tail ++ [i.1]
  decide (r.getD 0 0 = i.2.2.1) &&
    (decide (r.length = next.length) && (r.zip next).all fun p => link i ts p.1 p.2)

private theorem links_iff (i : TravelingRepairmanInstance) (ts : List ℕ) (a : ℕ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, b < i.1) :
    (((a :: bs).zip (bs ++ [i.1])).all fun p => link i ts p.1 p.2) = true ↔
      Arrivals i (a :: bs) (fun x => ts.getD x 0) := by
  induction bs generalizing a with
  | nil => simp [Arrivals, link]
  | cons b bs ih =>
    have hne := (hb b (by simp)).ne
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    simp only [Arrivals, List.isChain_cons_cons]
    refine and_congr ?_ (ih b (fun x hx => hb x (List.mem_cons_of_mem _ hx)))
    simp [link, hne]

private theorem pathCheck_iff {i : TravelingRepairmanInstance} {r ts : List ℕ}
    (hp : r.Perm (List.range i.1)) :
    pathCheck i r ts = true ↔ r.head? = some i.2.2.1 ∧ Arrivals i r (fun x => ts.getD x 0) := by
  cases r with
  | nil => simp [pathCheck]
  | cons a bs =>
    have lt (b) (h : b ∈ bs) : b < i.1 :=
      List.mem_range.mp (hp.mem_iff.mp (List.mem_cons_of_mem _ h))
    simp [pathCheck, links_iff i ts a bs lt, List.getD]

private def check (i : TravelingRepairmanInstance) (c : Certificate) : Bool :=
  let r := c.1
  let ts := c.2
  decide (i.2.2.1 < i.1) && permutation i.1 r && decide (i.2.1.length = i.1) &&
    (i.2.1.all fun row => decide (row.length = i.1)) && metric i r && pathCheck i r ts &&
    decide (ts.length = i.1) && decide (ts.getD i.2.2.1 0 = 0) && decide (ts.sum ≤ i.2.2.2)

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := TravelingRepairmanInstance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some c => check i c
  | _, _ => false

private theorem check_iff {i : TravelingRepairmanInstance} {r ts : List ℕ} :
    check i (r, ts) = true ↔ WellFormed i ∧ r.Perm (List.range i.1) ∧
      r.head? = some i.2.2.1 ∧ ValidTimes i r ts := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, WellFormed, ValidTimes]
  by_cases h : i.2.2.1 < i.1
  · rw [permutation_iff (by omega)]
    by_cases hp : r.Perm (List.range i.1)
    · rw [metric_iff (i := i) hp, pathCheck_iff (i := i) hp]
      tauto
    · simp [hp]
  · simp [h]

/-! ### Polynomial time on decoded data -/

open Decoded
open DecodedInputTests.Checks (lengthEq)

private theorem checkPoly : Test (fun z : TravelingRepairmanInstance × Certificate =>
    check z.1 z.2 = true) := by
  let Z := TravelingRepairmanInstance × Certificate
  have h := Readable.input (Γ := Z)
  have n := h.fst.fst
  have m := h.fst.snd.fst
  have s := h.fst.snd.snd.fst
  have k := h.fst.snd.snd.snd
  have r := h.snd.fst
  have ts := h.snd.snd
  have perm : Test (fun z : Z => permutation z.1.1 z.2.1 = true) := by
    simp only [permutation, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    apply Test.and ((lengthEq r n).and (Test.mem (.const 0) r))
    apply Test.all r
    have next := (Readable.input (Γ := Z × ℕ)).snd.add (.const 1)
    exact (Test.lt next n.lift).imp (Test.mem next r.lift)
  have rows : Test (fun z : Z => ∀ row ∈ z.1.2.1, row.length = z.1.1) := by
    apply Test.all m
    exact lengthEq Readable.input.snd n.lift
  have distances : Test (fun z : Z => metric z.1 z.2.1 = true) := by
    simp only [metric, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
    apply Test.and
    · apply Test.all r
      have a := (Readable.input (Γ := Z × ℕ)).snd
      exact Test.eq ((m.lift.get a []).get a 0) (.const 0)
    apply Test.and
    · apply Test.all r
      apply Test.all r.lift
      have pair := Readable.input (Γ := (Z × ℕ) × ℕ)
      have a := pair.fst.snd
      have b := pair.snd
      exact Test.eq ((m.lift.lift.get a []).get b 0) ((m.lift.lift.get b []).get a 0)
    · apply Test.all r
      apply Test.all r.lift
      apply Test.all r.lift.lift
      have triple := Readable.input (Γ := ((Z × ℕ) × ℕ) × ℕ)
      have a := triple.fst.fst.snd
      have b := triple.fst.snd
      have c := triple.snd
      have ma := m.lift.lift.lift.get a []
      have mb := m.lift.lift.lift.get b []
      exact Test.le (ma.get c 0) ((ma.get b 0).add (mb.get c 0))
  have shifted : Readable (fun z : Z => z.2.1.tail ++ [z.1.1]) := by
    obtain ⟨_, hr, er⟩ := r
    obtain ⟨_, hn, en⟩ := n
    exact ⟨_, polyAppend (hr.comp polyAfterFrame) (hn.comp polyDelimit),
      fun w z hw => MaximumLeafSpanningTree.decode_shift (er w z hw) (en w z hw)⟩
  have links : Test (fun z : Z => List.Forall₂ (fun a b => link z.1 z.2.2 a b = true)
      z.2.1 (z.2.1.tail ++ [z.1.1])) := by
    apply BusRouting.Reads.zip r shifted
    have pair := (Readable.input (Γ := Z × ℕ × ℕ)).snd
    have a := pair.fst
    have b := pair.snd
    simp only [link, Bool.or_eq_true, decide_eq_true_eq]
    exact (Test.eq b n.lift).or (Test.eq (ts.lift.get b 0)
      ((ts.lift.get a 0).add ((m.lift.get a []).get b 0)))
  have path := (Test.eq (r.get (.const 0) 0) s).and links
  have shape := (((Test.lt s n).and perm).and (lengthEq m n)).and rows
  have times := (((shape.and distances).and path).and (lengthEq ts n)).and
    (Test.eq (ts.get s 0) (.const 0))
  simpa only [check, pathCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall₂_iff_zip, Prod.forall] using times.and (Test.le ts.sum k)

/-- **TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem travelingRepairman_mem_NP :
    travelingRepairmanDec ∈ Cslib.Complexity.NP := by
  classical
  have nums := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable TravelingRepairmanInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list nums) (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TravelingRepairmanFeasible i)
    (check := fun i c => check i c = true) inst (polyDecodable_prod nums nums)
    (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkPoly ?_ ?_
  · cases hx : bitDecode (α := TravelingRepairmanInstance) x <;> simp [travelingRepairmanDec, hx]
  · rintro i ⟨r, ts⟩ hc
    obtain ⟨hi, hp, hs, ht⟩ := check_iff.mp hc
    exact ⟨hi, r, hp, hs, (validTimes_iff hp hs).mp ⟨ts, ht⟩⟩
  · rintro x i hx ⟨hw, r, hp, hs, hk⟩
    obtain ⟨ts, ht⟩ := (validTimes_iff hp hs).mpr hk
    refine ⟨(r, ts), check_iff.mpr ⟨hw, hp, hs, ht⟩, ?_⟩
    -- The matrix pays for the number of locations, and the budget bounds each arrival time.
    have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le (a := i.1) (bs := i.2.1)
      (c := i.2.2) hx
    have hsk := (decode_pair_fields (decode_pair_fields hx).2).2
    have hsize := NatPair.decoded_payload_length_le hsk
    rw [BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat] at hsize
    have hb : i.2.2.2.size ≤ x.length + 1 :=
      (Nat.le_add_left _ _).trans (hsize.trans (Nat.add_le_add_right
        ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1))
    have hr := bounded_nat_list_encode_length_le r x.length
      ((hp.length_eq.trans List.length_range).le.trans hn)
      (fun _ ha => (List.mem_range.mp (hp.mem_iff.mp ha)).trans_le hn)
    have ht' := list_nat_encode_length_le ts (x.length + 1) fun _ ha =>
      (Nat.size_le_size ((List.le_sum_of_mem ha).trans ht.2.2.2)).trans hb
    have hts := ht'.trans (Nat.mul_le_mul_right _ (ht.1.le.trans hn))
    simp [Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.TravelingRepairman
