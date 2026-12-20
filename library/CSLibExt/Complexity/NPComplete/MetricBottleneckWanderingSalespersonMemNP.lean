/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.List.Perm.Subperm

/-!
# METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP

The path doubles as the list of indices for all the checks. Its length must be `m`, it must
contain `m - 1`, and every positive entry must have a predecessor in the list. This forces the
path to be a permutation without ever looping up to a binary number supplied by the input.

A second list supplies sums of pairs of distances. For each triangle the verifier looks for a
sum in this list, checks the addition with the SUBSET SUM verifier and compares the sum with
the direct distance. One sum per ordered triple suffices. `Reads` and `Tests` compose the raw
frame operations while tracking their meaning on every successful decode.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open BottleneckTravelingSalesman (dist)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := MetricBottleneckWanderingSalespersonInstance
private abbrev Certificate := List ℕ × List ℕ

/-- All quantifiers in the check range over lists in the instance or the certificate. -/
private def check (i : Instance) (w : Certificate) : Prop :=
  let m := i.1.1
  let d := dist i.1.2.1
  let p := w.1
  p.length = m ∧
  (∃ j ∈ p, j + 1 = m ∧ p.getD j 0 = i.2.2) ∧
  (∀ j ∈ p, 0 < j → ∃ k ∈ p, k + 1 = j) ∧
  p.getD 0 0 = i.2.1 ∧
  (∀ j ∈ p, ∀ k ∈ p, j + 1 = k → d (p.getD j 0) (p.getD k 0) ≤ i.1.2.2) ∧
  i.1.2.1.length = m ∧ (∀ row ∈ i.1.2.1, row.length = m) ∧
  (∀ a ∈ p, ∀ b ∈ p, d a b = d b a) ∧ (∀ a ∈ p, d a a = 0) ∧
  (∀ a ∈ p, ∀ b ∈ p, ¬ a = b → 0 < d a b) ∧ 0 < i.1.2.2 ∧
  (∀ a ∈ p, ∀ b ∈ p, ∀ c ∈ p, ∃ t ∈ w.2, d a b + d b c = t ∧ d a c ≤ t) ∧
  i.2.1 < m ∧ i.2.2 < m

private theorem sound {i : Instance} {w : Certificate} (h : check i w) :
    WellFormed i ∧ MetricBottleneckWanderingSalespersonFeasible i := by
  obtain ⟨hlen, ⟨last, hl, hm, hf⟩, hprev, hs, hstep, hrows, hrow, hsym, hdiag, hpos,
    hK, htri, hstart, hend⟩ := h
  have mem (a : ℕ) (ha : a < i.1.1) : a ∈ w.1 := by
    have hle : a ≤ last := by omega
    refine Nat.decreasingInduction (motive := fun j _ => j ∈ w.1) ?_ hl hle
    intro k _ ih
    obtain ⟨b, hb, he⟩ := hprev _ ih (by omega)
    exact Nat.succ.inj he ▸ hb
  refine ⟨⟨⟨by omega, hrows, hrow, fun a ha b hb => hsym a (mem a ha) b (mem b hb),
    fun a ha => hdiag a (mem a ha), fun a ha b hb => hpos a (mem a ha) b (mem b hb), hK⟩,
    ?_, hstart, hend⟩, w.1, ?_, ?_, ?_, fun j hj => hstep j (mem j (by omega)) _ (mem _ hj) rfl⟩
  · intro a ha b hb c hc
    obtain ⟨t, -, ht, hle⟩ := htri a (mem a ha) b (mem b hb) c (mem c hc)
    exact ht.symm ▸ hle
  · have sub := List.subperm_of_subset List.nodup_range fun a ha => mem a (List.mem_range.mp ha)
    exact (sub.perm_of_length_le (by simp [hlen])).symm
  · have h0 : 0 < w.1.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, ← List.getD_eq_getElem _ 0 h0, hs]
  · have hlt : last < w.1.length := by omega
    rw [List.getLast?_eq_getElem?, show w.1.length - 1 = last by omega,
      List.getElem?_eq_getElem hlt, ← List.getD_eq_getElem _ 0 hlt, hf]

private def sums (d : List (List ℕ)) (p : List ℕ) : List ℕ :=
  p.flatMap fun a => p.flatMap fun b => p.map fun c => dist d a b + dist d b c

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MetricBottleneckWanderingSalespersonFeasible i) :
    ∃ p : List ℕ, p.Perm (List.range i.1.1) ∧ check i (p, sums i.1.2.1 p) := by
  obtain ⟨⟨hm, hrows, hrow, hsym, hdiag, hpos, hK⟩, htri, hstart, hend⟩ := hw
  obtain ⟨p, hp, hs, hf, hstep⟩ := hf
  have mem (a : ℕ) : a ∈ p ↔ a < i.1.1 := hp.mem_iff.trans List.mem_range
  have hlen : p.length = i.1.1 := hp.length_eq.trans List.length_range
  have h0 : 0 < p.length := by omega
  have hl : p.length - 1 < p.length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.some.injEq] at hs
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] at hf
  refine ⟨p, hp, hlen, ⟨p.length - 1, (mem _).2 (by omega), by omega, ?_⟩, ?_, ?_, ?_,
    hrows, hrow, fun a ha b hb => hsym a ((mem a).1 ha) b ((mem b).1 hb),
    fun a ha => hdiag a ((mem a).1 ha), fun a ha b hb => hpos a ((mem a).1 ha) b ((mem b).1 hb),
    hK, ?_, hstart, hend⟩
  · exact (List.getD_eq_getElem _ _ hl).trans hf
  · intro j hj hj0
    exact ⟨j - 1, (mem _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((mem j).1 hj)), by omega⟩
  · exact (List.getD_eq_getElem _ _ h0).trans hs
  · rintro j _ _ hk rfl
    exact hstep j ((mem _).1 hk)
  · intro a ha b hb c hc
    exact ⟨_, List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨c, hc, rfl⟩⟩⟩,
      rfl, htri a ((mem _).1 ha) b ((mem _).1 hb) c ((mem _).1 hc)⟩

/-! ### Polynomial-time checks on decoded data -/

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- Reading a field may return any payload decoding to its value, not just a canonical one. -/
private def Reads (f : α → β) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

/-- A test only needs to agree with the predicate when the input decodes. -/
private def Tests (P : α → Prop) : Prop :=
  ∃ t : List Bool → Bool, IsPolyTime t ∧ ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

private theorem Reads.input : Reads (fun a : α => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun _ _ h => h⟩

private theorem Reads.fst {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (h x a hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (h x a hx)).2⟩

private theorem Reads.const (n : ℕ) : Reads (fun _ : α => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

-- Empty payloads give the defaults for both kinds of lookup (row and entry). The length
-- bound will also control the binary sizes of the distances in a witness.
private theorem lookup {s : List Bool} {l : List β} (h : bitDecode s = some l)
    (j : List Bool) {d : β} (hd : bitDecode [] = some d) :
    bitDecode (frameAt j s) = some (l.getD (decodeNat j) d) ∧ (frameAt j s).length ≤ s.length := by
  have hb := h
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at hb
  obtain ⟨bs, he, hm⟩ := Option.bind_eq_some_iff.mp hb
  have hlen := length_eq_of_mapM_eq_some bitDecode hm
  by_cases hj : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    refine ⟨frameAt_decode h hj, ?_⟩
    have hlt : decodeNat j < bs.length := by omega
    have hmem : delimit bs[decodeNat j] ∈ bs.map delimit :=
      List.mem_map_of_mem (List.getElem_mem hlt)
    have hle : (delimit bs[decodeNat j]).length ≤ ((bs.map delimit).map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hmem)
    rw [length_delimit, ← List.length_flatten, ← blocks_decode_sound he] at hle
    simp only [frameAt, he, List.getD_eq_getElem _ _ hlt]
    omega
  · simp only [frameAt, he, List.getD_eq_default l d (by omega : l.length ≤ decodeNat j),
      List.getD_eq_default bs [] (by omega : bs.length ≤ decodeNat j), hd, List.length_nil,
      Nat.zero_le, and_self]

private theorem Reads.get {f : α → List β} {g : α → ℕ} {d : β} (hf : Reads f) (hg : Reads g)
    (hd : bitDecode [] = some d) : Reads (fun a => (f a).getD (g a) d) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, h'⟩ := hg
  refine ⟨_, polyFrameAt hk hr, fun x a hx => ?_⟩
  have e : decodeNat (k x) = g a := Option.some.inj (h' x a hx)
  simpa only [e] using (lookup (h x a hx) (k x) hd).1

private theorem Tests.and {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨p, h, h'⟩ := hp
  obtain ⟨q, k, k'⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and h k, fun x a hx => by
    rw [Bool.and_eq_true, h' x a hx, k' x a hx]⟩

private theorem Tests.neg {P : α → Prop} (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨p, h, h'⟩ := hp
  exact ⟨_, polyNotB h, fun x a hx => by simp [← h' x a hx]⟩

private theorem Tests.imp {P Q : α → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem Tests.all {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun z : α × β => P z.1 z.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨p, k, k'⟩ := hp
  let body := fun x y => p (delimit x ++ y)
  have hb : IsPolyTime fun s => body (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp k
  refine ⟨_, polyAllF hb Cslib.Complexity.isPolyTime_id hr, fun x a hx => ?_⟩
  rw [allF_decode (h x a hx) (Q := fun b => decide (P a b))]
  · simp [List.all_eq_true]
  · intro y b hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k' _ (a, b) (by simp [bitDecode_prod_eq, hx, hy])

private theorem Tests.some {f : α → List β} {P : α → β → Prop} (hf : Reads f)
    (hp : Tests (fun z : α × β => P z.1 z.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.all (P := fun a b => ¬ P a b) hf hp.neg).neg

private theorem Tests.count {f : α → List β} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length = g a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨k, hk, h'⟩ := hg
  refine ⟨_, polyFrameCountEq hk hr, fun x a hx => ?_⟩
  rw [frameCountEq_decode (h x a hx), decide_eq_true_eq,
    show decodeNat (k x) = g a from Option.some.inj (h' x a hx)]

private theorem Reads.nat {f : α → ℕ} (hf : Reads f) :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧
      ∀ x a, bitDecode x = some a → decodeNat (r x) = f a := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨r, hr, fun x a hx => Option.some.inj (h x a hx)⟩

variable {f g u : α → ℕ}

private theorem Tests.eq (hf : Reads f) (hg : Reads g) : Tests (fun a => f a = g a) := by
  obtain ⟨r, hr, h⟩ := hf.nat
  obtain ⟨k, hk, h'⟩ := hg.nat
  exact ⟨_, polyNatEq hr hk, fun x a hx => by rw [decide_eq_true_eq, h x a hx, h' x a hx]⟩

private theorem Tests.lt (hf : Reads f) (hg : Reads g) : Tests (fun a => f a < g a) := by
  obtain ⟨r, hr, h⟩ := hf.nat
  obtain ⟨k, hk, h'⟩ := hg.nat
  exact ⟨_, polyNatLt hr hk, fun x a hx => by rw [decide_eq_true_eq, h x a hx, h' x a hx]⟩

private theorem Tests.le (hf : Reads f) (hg : Reads g) : Tests (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (Tests.lt hg hf).neg

open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF

-- Only the SUBSET SUM verifier needs canonical number encodings.
private theorem Reads.canonical (hf : Reads f) :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧
      ∀ x a, bitDecode x = some a → r x = encodeNat (f a) := by
  obtain ⟨r, hr, h⟩ := hf.nat
  exact ⟨_, hr.comp NormalizeMachine.isPolyTime_normalizeNat, fun x a hx => by
    rw [Function.comp_apply, normalizeNat_eq_encode_decode, h x a hx]⟩

private theorem Tests.sum (hf : Reads f) (hg : Reads g) (hu : Reads u) :
    Tests (fun a => f a + g a = u a) := by
  obtain ⟨r, hr, h⟩ := hf.canonical
  obtain ⟨k, hk, h'⟩ := hg.canonical
  obtain ⟨t, ht, h''⟩ := hu.canonical
  have hpair := StreamScan.polyPair (polyPack ht (polyPack hr (polyPack hk (polyConst []))))
    (polyConst [true, true])
  refine ⟨_, hpair.comp isPolyTime_ssCheck, fun x a hx => ?_⟩
  simp only [Function.comp_apply, h x a hx, h' x a hx, h'' x a hx, List.append_nil]
  simpa [encodeSS, SSVerify.pick] using SSVerify.ssCheck_encode [f a, g a] (u a) [true, true]

end

-- Apply one rule for each connective, quantifier, field projection and lookup in the check.
private theorem tests_check : Tests (fun q : Instance × Certificate => check q.1 q.2) := by
  unfold check BottleneckTravelingSalesman.dist
  repeat' first
    | apply Tests.and
    | apply Tests.all
    | apply Tests.some
    | apply Tests.neg
    | apply Tests.imp
    | apply Tests.count
    | apply Tests.sum
    | apply Tests.eq
    | apply Tests.lt
    | apply Tests.le
    | exact Reads.input
    | exact Reads.const _
    | apply Reads.fst
    | apply Reads.snd
    | refine Reads.get ?_ ?_ rfl

/-! ### Certificate size -/

open Cslib.Complexity.FramedCNF

private theorem distance_bound {r : List Bool} {rows : List (List ℕ)} (hr : bitDecode r = some rows)
    (a b : ℕ) : dist rows a b < 2 ^ (r.length + 1) := by
  obtain ⟨hrow, hlen⟩ := lookup hr (bitEncode a) (d := []) rfl
  obtain ⟨he, hlen'⟩ := lookup hrow (bitEncode b) (d := 0) rfl
  have dec (n : ℕ) : decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  rw [dec, dec] at he
  apply Nat.size_le.mp
  rw [← BinaryNatEncoding.length_encodeNat, BottleneckTravelingSalesman.dist,
    ← show decodeNat (frameAt (bitEncode b) (frameAt (bitEncode a) r)) = _ from Option.some.inj he,
    ← normalizeNat_eq_encode_decode]
  exact (length_normalizeNat_le _).trans (Nat.add_le_add_right (hlen'.trans hlen) 1)

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  C 2 * (X * (C 2 * X + 1)) + 1 + X ^ 3 * (C 2 * (X + C 2) + 1)

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {p : List ℕ} (hp : p.Perm (List.range i.1.1)) :
    (bitEncode (p, sums i.1.2.1 p)).length ≤ budget.eval x.length := by
  have hr := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).1).2).1
  have hlen := length_frames x
  have hmid := length_frames (firstFrame x)
  have hrow := length_frames (afterFrame (firstFrame x))
  have hm : i.1.1 ≤ x.length := by
    rw [← hw.1.2.1]
    exact (decoded_list_length_le hr).trans (by omega)
  have hpLen : p.length = i.1.1 := hp.length_eq.trans List.length_range
  have hpath := bounded_nat_list_encode_length_le p x.length (hpLen.le.trans hm)
    fun a ha => lt_of_lt_of_le (List.mem_range.mp (hp.mem_iff.mp ha)) hm
  have hsum := list_nat_encode_length_le (sums i.1.2.1 p) (x.length + 2) (by
    intro t ht
    simp only [sums, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, -, b, -, c, -, rfl⟩ := ht
    have hdist (u v : ℕ) : dist i.1.2.1 u v < 2 ^ (x.length + 1) :=
      (distance_bound hr u v).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.size_le, pow_succ]
    have := hdist a b
    have := hdist b c
    omega)
  have hs : (sums i.1.2.1 p).length = i.1.1 ^ 3 := by
    simp [sums, List.length_flatMap, List.map_const', hpLen, pow_succ, Nat.mul_assoc]
  rw [hs] at hsum
  have hbound := hsum.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3))
  change (delimit (bitEncode p) ++ bitEncode (sums i.1.2.1 p)).length ≤ _
  simp only [List.length_append, length_delimit, budget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
  omega

/-! ### The verifier on bit strings -/

private theorem verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ (i : Instance) (c : Certificate),
        bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨t, ht, spec⟩ := tests_check
  have hlist := polyDecodable_list polyDecodable_nat
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list hlist) polyDecodable_nat)) hpair
  have hd := polyDecodable_prod hi (polyDecodable_prod hlist hlist)
  let accept := fun s => (bitDecode (α := Instance × Certificate) s).isSome && t s
  have ha : IsPolyTime accept :=
    IsPolyTime.combine Bool.and (hd id Cslib.Complexity.isPolyTime_id) ht
  refine ⟨fun q => accept (delimit q.1 ++ q.2), ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    refine polyFromRaw ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp ha) ?_
    rintro ⟨x, w⟩
    change accept (delimit (StreamScan.unframeBits (firstFrame (delimit (bitEncode x) ++
      bitEncode w))) ++ StreamScan.unframeBits (afterFrame (delimit (bitEncode x) ++
      bitEncode w))) = _
    simp only [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]
  · intro x w
    have he := bitDecode_prod_eq (α := Instance) (β := Certificate) (delimit x ++ w)
    cases hx : bitDecode (α := Instance) x with
    | none => simp [accept, he, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [accept, he, hx, hw]
      | some c =>
        have h : bitDecode (delimit x ++ w) = some (i, c) := by simp [he, hx, hw]
        simp [accept, h, spec _ _ h]

/-- **METRIC BOTTLENECK WANDERING SALESPERSON belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem metricBottleneckWanderingSalesperson_mem_NP :
    metricBottleneckWanderingSalespersonDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨budget, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [metricBottleneckWanderingSalespersonDec, hx, spec]
  | some i =>
    simp only [metricBottleneckWanderingSalespersonDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨p, hp, h⟩ := complete hw hf
      exact ⟨_, short hx hw hp, (spec _ _).2 ⟨i, _, hx, bitDecode_bitEncode _, h⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨j, c, hj, -, hc⟩ := (spec _ _).1 hv
      exact Option.some.inj (hj.symm.trans hx) ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
