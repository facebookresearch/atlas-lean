/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two-processor chain scheduling with a total completion time bound is in NP

A certificate supplies a list covering the task indices and its upper endpoint, start and
completion times, and partial sums of completion times. Checking successive partial sums avoids
multiplication, since the weights must all be one. A capacity violation is witnessed by three
distinct tasks whose intervals intersect, so the verifier never scans the binary time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TwoProcessorTreePrecedenceCompletionTime hiding WellFormed
open SchedulingToMinimizeWeightedCompletionTime (taskLength running weightedCompletionTime weight)

private abbrev Bits := List Bool
private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Input := Inst × Cert

/-! ### Compiling the checks on decoded data

`Reads` and `Tests` keep the actual input payloads, which need not be canonical. The raw
machines run in polynomial time even on malformed data. A separate decoding guard rejects it.
-/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Reads (f : Γ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests (p : Γ → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ p a)

private theorem Reads.input : Reads (fun a : Γ => a) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun _ _ h => h⟩

private theorem Reads.const (a : α) : Reads (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.left {f : Γ → α × β} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (hs x a hx)).1⟩

private theorem Reads.right {f : Γ → α × β} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (hs x a hx)).2⟩

private theorem natValue {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem Reads.lookup {f : Γ → List α} {k : Γ → ℕ} (d : α) (hf : Reads f)
    (hk : Reads k) : Reads (fun a => (f a).getD (k a) d) := by
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨j, hj, ht⟩ := hk
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  dsimp only
  simp only [frameLt_decode (hs x a hx), ← natValue (ht x a hx), decide_eq_true_eq]
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ h]
    exact frameAt_decode (hs x a hx) h
  · rename_i h
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h), bitDecode_bitEncode]

private theorem Tests.and {p q : Γ → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun a => p a ∧ q a) := by
  obtain ⟨g, hg, hs⟩ := hp
  obtain ⟨j, hj, ht⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and hg hj, fun x a hx => ?_⟩
  rw [Bool.and_eq_true, hs x a hx, ht x a hx]

private theorem Tests.neg {p : Γ → Prop} (hp : Tests p) : Tests (fun a => ¬ p a) := by
  obtain ⟨g, hg, hs⟩ := hp
  refine ⟨_, polyNotB hg, fun x a hx => ?_⟩
  simp [← hs x a hx]

private theorem Tests.imp {p q : Γ → Prop} (hp : Tests p) (hq : Tests q) :
    Tests (fun a => p a → q a) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem decodePacked (x y : Bits) : bitDecode (α := Γ × α) (delimit x ++ y) =
    (match bitDecode (α := Γ) x, bitDecode (α := α) y with
      | some a, some b => some (a, b)
      | _, _ => none) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := Γ) u, bitDecode (α := α) v with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]

private theorem Tests.all {f : Γ → List α} {p : Γ → α → Prop} (hf : Reads f)
    (hp : Tests (fun a : Γ × α => p a.1 a.2)) : Tests (fun a => ∀ b ∈ f a, p a b) := by
  classical
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨j, hj, ht⟩ := hp
  let test (x y : Bits) := j (delimit x ++ y)
  have htest : IsPolyTime fun s => test (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hj
  have hid : IsPolyTime (id : Bits → Bits) := isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  refine ⟨_, polyAllF (P := test) htest hid hg, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun b => decide (p a b)) (hs x a hx) _, List.all_eq_true]
  · simp
  · intro y b hy
    have hxy : bitDecode (delimit x ++ y) = some (a, b) := by
      simp [decodePacked, hx, hy]
    exact Bool.eq_iff_iff.mpr ((ht _ _ hxy).trans decide_eq_true_iff.symm)

private theorem Tests.any {f : Γ → List α} {p : Γ → α → Prop} (hf : Reads f)
    (hp : Tests (fun a : Γ × α => p a.1 a.2)) : Tests (fun a => ∃ b ∈ f a, p a b) := by
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.all (p := fun a b => ¬ p a b) hf hp.neg).neg

private theorem Tests.ltLength {k : Γ → ℕ} {f : Γ → List α} (hk : Reads k) (hf : Reads f) :
    Tests (fun a => k a < (f a).length) := by
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨j, hj, ht⟩ := hk
  refine ⟨_, polyFrameLt hj hg, fun x a hx => ?_⟩
  rw [frameLt_decode (hs x a hx), natValue (ht x a hx), decide_eq_true_eq]

private theorem Tests.lengthEq {f : Γ → List α} {k : Γ → ℕ} (hf : Reads f) (hk : Reads k) :
    Tests (fun a => (f a).length = k a) := by
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨j, hj, ht⟩ := hk
  refine ⟨_, polyFrameCountEq hj hg, fun x a hx => ?_⟩
  rw [frameCountEq_decode (hs x a hx), natValue (ht x a hx), decide_eq_true_eq]

variable {a b c : Γ → ℕ}

private theorem Tests.eq (ha : Reads a) (hb : Reads b) : Tests (fun z => a z = b z) := by
  obtain ⟨g, hg, hs⟩ := ha
  obtain ⟨j, hj, ht⟩ := hb
  refine ⟨_, polyNatEq hg hj, fun x z hx => ?_⟩
  rw [natValue (hs x z hx), natValue (ht x z hx), decide_eq_true_eq]

private theorem Tests.lt (ha : Reads a) (hb : Reads b) : Tests (fun z => a z < b z) := by
  obtain ⟨g, hg, hs⟩ := ha
  obtain ⟨j, hj, ht⟩ := hb
  refine ⟨_, polyNatLt hg hj, fun x z hx => ?_⟩
  rw [natValue (hs x z hx), natValue (ht x z hx), decide_eq_true_eq]

private theorem Tests.le (ha : Reads a) (hb : Reads b) : Tests (fun z => a z ≤ b z) := by
  simpa only [not_lt] using (Tests.lt hb ha).neg

-- Use the public SUBSET-SUM checker with both summands selected. Normalize all three
-- operands, as the checker uses canonical encodings even when the schedule does not.
private theorem Tests.addEq (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun z => a z + b z = c z) := by
  obtain ⟨u, hu, su⟩ := ha
  obtain ⟨v, hv, sv⟩ := hb
  obtain ⟨w, hw, sw⟩ := hc
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have pair := polyPair (polyPack (hw.comp hn) (polyPack (hu.comp hn)
    ((hv.comp hn).comp polyDelimit))) (polyConst [true, true])
  refine ⟨_, pair.comp Cslib.Complexity.Karp.isPolyTime_ssCheck, fun x z hx => ?_⟩
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    natValue (su x z hx), natValue (sv x z hx), natValue (sw x z hx)]
  simpa [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] using
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode [a z, b z] (c z) [true, true]

end

/-! ### The certificate relation

In `z = (i, indices, starts, finishes, totals)`, the three time lists are tables indexed by
job number, not by position in `indices`. Missing entries mean zero: this still defines a full
candidate schedule, checked at every job. The ledger checks that `total z k` is the sum of
completion times of jobs numbered strictly below `k`, for `k` up to the number of jobs.
-/

private def start (z : Input) (a : ℕ) := z.2.2.1.getD a 0
private def finish (z : Input) (a : ℕ) := z.2.2.2.1.getD a 0
private def total (z : Input) (a : ℕ) := z.2.2.2.2.getD a 0

-- Starting at the number of jobs and going backwards, these checks force every index to
-- occur, even if the supplied list is unordered or contains duplicates.
private def Ledger (z : Input) : Prop :=
  total z 0 = 0 ∧
  (∃ n ∈ z.2.1, z.1.2.1.length = n ∧ total z n ≤ z.1.2.2.1) ∧
  ∀ a ∈ z.2.1, 0 < a → ∃ b ∈ z.2.1, b + 1 = a ∧ total z b + finish z b = total z a

private def Every (z : Input) (p : ℕ → Prop) : Prop :=
  ∀ a ∈ z.2.1, a < z.1.2.1.length → p a

private def Edge (z : Input) (a b : ℕ) : Prop := (a, b) ∈ z.1.2.2.2

private def Next (z : Input) (a b : ℕ) : Prop :=
  Edge z a b ∧ Every z fun c => ¬ (Edge z a c ∧ Edge z c b)

private def OrderCheck (z : Input) : Prop :=
  (Every z fun a => ¬ Edge z a a) ∧
  Every z fun a => Every z fun b => Every z fun c =>
    (Edge z a b → Edge z b c → Edge z a c) ∧
    (Next z a b → Next z a c → b = c) ∧ (Next z b a → Next z c a → b = c)

private def Fields (z : Input) : Prop :=
  z.1.1 = 2 ∧ 0 < z.1.2.2.1 ∧
  (∀ p ∈ z.1.2.1, 0 < p.1 ∧ p.2 = 1) ∧
  (∀ p ∈ z.1.2.2.2, p.1 < z.1.2.1.length ∧ p.2 < z.1.2.1.length)

private def Timing (z : Input) : Prop :=
  Every z fun a => start z a + (z.1.2.1.getD a (0, 0)).1 = finish z a ∧
    Every z fun b => Edge z a b → finish z a ≤ start z b

-- Three half-open intervals intersect iff every start precedes every finish.
private def Early (z : Input) (a b c : ℕ) : Prop :=
  start z a < finish z a ∧ start z a < finish z b ∧ start z a < finish z c

private def Capacity (z : Input) : Prop :=
  Every z fun a => Every z fun b => Every z fun c =>
    a ≠ b → a ≠ c → b ≠ c → ¬ (Early z a b c ∧ Early z b c a ∧ Early z c a b)

private def Accept (z : Input) : Prop :=
  Ledger z ∧ Fields z ∧ OrderCheck z ∧ Timing z ∧ Capacity z

section

variable {Γ : Type} [BitstringEncoding Γ] {z : Γ → Input} {a b c : Γ → ℕ}

private theorem Reads.outer {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {f : Γ → α} (hf : Reads f) : Reads (fun q : Γ × δ => f q.1) := by
  obtain ⟨g, hg, hs⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ h => hs _ _ (decode_pair_fields h).1⟩

private theorem Tests.every {p : Γ → ℕ → Prop} (hz : Reads z)
    (hp : Tests (fun q : Γ × ℕ => p q.1 q.2)) : Tests (fun x => Every (z x) (p x)) := by
  unfold Every
  apply Tests.all hz.right.left
  exact Tests.imp (Tests.ltLength Reads.input.right hz.outer.left.right.left) hp

private theorem Tests.edge (hz : Reads z) (ha : Reads a) (hb : Reads b) :
    Tests (fun x => Edge (z x) (a x) (b x)) := by
  have h := Tests.any (p := fun x (p : ℕ × ℕ) => p.1 = a x ∧ p.2 = b x)
    hz.left.right.right.right
    ((Tests.eq Reads.input.right.left ha.outer).and (Tests.eq Reads.input.right.right hb.outer))
  simpa [Edge, ← Prod.ext_iff] using h

private theorem Tests.next (hz : Reads z) (ha : Reads a) (hb : Reads b) :
    Tests (fun x => Next (z x) (a x) (b x)) := by
  unfold Next
  apply Tests.and (Tests.edge hz ha hb)
  apply Tests.every hz
  exact ((Tests.edge hz.outer ha.outer Reads.input.right).and
    (Tests.edge hz.outer Reads.input.right hb.outer)).neg

private theorem Reads.startAt (hz : Reads z) (ha : Reads a) : Reads (fun x => start (z x) (a x)) :=
  Reads.lookup 0 hz.right.right.left ha

private theorem Reads.endAt (hz : Reads z) (ha : Reads a) : Reads (fun x => finish (z x) (a x)) :=
  Reads.lookup 0 hz.right.right.right.left ha

private theorem Reads.sumAt (hz : Reads z) (ha : Reads a) : Reads (fun x => total (z x) (a x)) :=
  Reads.lookup 0 hz.right.right.right.right ha

private theorem Tests.early (hz : Reads z) (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Tests (fun x => Early (z x) (a x) (b x) (c x)) :=
  (Tests.lt (hz.startAt ha) (hz.endAt ha)).and ((Tests.lt (hz.startAt ha) (hz.endAt hb)).and
    (Tests.lt (hz.startAt ha) (hz.endAt hc)))

end

private theorem testsLedger : Tests Ledger := by
  unfold Ledger
  have z : Reads (fun x : Input => x) := Reads.input
  refine Tests.and (Tests.eq (z.sumAt (Reads.const 0)) (Reads.const 0)) (Tests.and ?_ ?_)
  · apply Tests.any z.right.left
    exact (Tests.lengthEq z.outer.left.right.left Reads.input.right).and
      (Tests.le (z.outer.sumAt Reads.input.right) z.outer.left.right.right.left)
  · apply Tests.all z.right.left
    apply Tests.imp (Tests.lt (Reads.const 0) Reads.input.right)
    apply Tests.any z.outer.right.left
    have w : Reads (fun x : (Input × ℕ) × ℕ => x) := Reads.input
    exact (Tests.addEq w.right (Reads.const 1) w.left.right).and
      (Tests.addEq (w.left.left.sumAt w.right) (w.left.left.endAt w.right)
        (w.left.left.sumAt w.left.right))

private theorem testsFields : Tests Fields := by
  unfold Fields
  have z : Reads (fun x : Input => x) := Reads.input
  refine Tests.and (Tests.eq z.left.left (Reads.const 2))
    (Tests.and (Tests.lt (Reads.const 0) z.left.right.right.left) (Tests.and ?_ ?_))
  · apply Tests.all z.left.right.left
    exact (Tests.lt (Reads.const 0) Reads.input.right.left).and
      (Tests.eq Reads.input.right.right (Reads.const 1))
  · apply Tests.all z.left.right.right.right
    exact (Tests.ltLength Reads.input.right.left z.outer.left.right.left).and
      (Tests.ltLength Reads.input.right.right z.outer.left.right.left)

private theorem testsOrder : Tests OrderCheck := by
  unfold OrderCheck
  apply Tests.and
  · apply Tests.every Reads.input
    exact (Tests.edge Reads.input.left Reads.input.right Reads.input.right).neg
  · apply Tests.every Reads.input
    apply Tests.every Reads.input.left
    apply Tests.every Reads.input.left.left
    have w : Reads (fun x : ((Input × ℕ) × ℕ) × ℕ => x) := Reads.input
    have h := w.left.left.left
    have a := w.left.left.right
    have b := w.left.right
    have c := w.right
    exact ((Tests.edge h a b).imp ((Tests.edge h b c).imp (Tests.edge h a c))).and
      (((Tests.next h a b).imp ((Tests.next h a c).imp (Tests.eq b c))).and
        ((Tests.next h b a).imp ((Tests.next h c a).imp (Tests.eq b c))))

private theorem testsTiming : Tests Timing := by
  unfold Timing
  apply Tests.every Reads.input
  have z : Reads (fun x : Input × ℕ => x) := Reads.input
  apply Tests.and (Tests.addEq (z.left.startAt z.right)
    (Reads.lookup (0, 0) z.left.left.right.left z.right).left (z.left.endAt z.right))
  apply Tests.every z.left
  exact (Tests.edge z.outer.left z.outer.right Reads.input.right).imp
    (Tests.le (z.outer.left.endAt z.outer.right) (z.outer.left.startAt Reads.input.right))

private theorem testsCapacity : Tests Capacity := by
  unfold Capacity
  apply Tests.every Reads.input
  apply Tests.every Reads.input.left
  apply Tests.every Reads.input.left.left
  have w : Reads (fun x : ((Input × ℕ) × ℕ) × ℕ => x) := Reads.input
  have h := w.left.left.left
  have a := w.left.left.right
  have b := w.left.right
  have c := w.right
  exact (Tests.eq a b).neg.imp ((Tests.eq a c).neg.imp ((Tests.eq b c).neg.imp
    ((Tests.early h a b c).and ((Tests.early h b c a).and (Tests.early h c a b))).neg))

/-! ### Reading a schedule from the certificate -/

open TwoProcessorTreePrecedenceCompletionTime renaming Task → Job

private theorem Ledger.mem {z : Input} (h : Ledger z) {k : ℕ} (hk : k ≤ z.1.2.1.length) :
    k ∈ z.2.1 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    obtain ⟨n, hn, he, -⟩ := h.2.1
    exact he.symm ▸ hn
  | of_succ k _ ih =>
    obtain ⟨b, hb, he, -⟩ := h.2.2 (k + 1) ih (Nat.succ_pos _)
    exact Nat.succ.inj he ▸ hb

private theorem Ledger.bound {z : Input} (h : Ledger z) :
    ∑ a : Job z.1, finish z a ≤ z.1.2.2.1 := by
  have hs (k : ℕ) (hk : k ≤ z.1.2.1.length) :
      ∑ a ∈ Finset.range k, finish z a = total z k := by
    induction k with
    | zero => simpa using h.1.symm
    | succ k ih =>
      obtain ⟨b, -, he, hadd⟩ := h.2.2 _ (h.mem hk) (Nat.succ_pos k)
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      exact Nat.succ.inj he ▸ hadd
  obtain ⟨n, -, he, hb⟩ := h.2.1
  rw [Fin.sum_univ_eq_sum_range (finish z), hs _ le_rfl, he]
  exact hb

private theorem every_iff {z : Input} (h : Ledger z) (p : ℕ → Prop) :
    Every z p ↔ ∀ a : Job z.1, p a :=
  ⟨fun he a => he _ (h.mem a.isLt.le) a.isLt, fun he a _ ha => he ⟨a, ha⟩⟩

private theorem order_iff {z : Input} (h : Ledger z) :
    OrderCheck z ↔ IsStrictOrder (Job z.1) (Prec z.1) ∧ IsInTree z.1 ∧ IsOutTree z.1 := by
  simp only [OrderCheck, Next, every_iff h, ← Fin.ext_iff]
  constructor
  · rintro ⟨hi, hall⟩
    exact ⟨{ irrefl := hi, trans := fun a b c => (hall a b c).1 },
      fun a b c => (hall a b c).2.1, fun a b c => (hall a b c).2.2⟩
  · rintro ⟨ho, hi, hout⟩
    exact ⟨ho.irrefl, fun a b c => ⟨ho.trans a b c, hi a b c, hout a b c⟩⟩

private theorem wellFormed_iff {z : Input} (h : Ledger z) :
    Fields z ∧ OrderCheck z ↔ WellFormed z.1 := by
  rw [order_iff h]
  constructor
  · rintro ⟨⟨hm, hk, hj, hp⟩, ho, hi, hout⟩
    have hw := fun p h => (hj p h).2
    have hm' : 0 < z.1.1 := by omega
    exact ⟨⟨⟨hm', fun p h => ⟨(hj p h).1, by rw [hw p h]; decide⟩, hk⟩, hm,
      fun p h q h' => (hw p h).trans (hw q h').symm, hp, ho, Or.inl hi⟩, hi, hout, hw⟩
  · rintro ⟨⟨⟨-, hj, hk⟩, hm, -, hp, ho, -⟩, hi, hout, hw⟩
    exact ⟨⟨hm, hk, fun p h => ⟨(hj p h).1, hw p h⟩, hp⟩, ho, hi, hout⟩

private def schedule (z : Input) (a : Job z.1) := start z a

private theorem timing_iff {z : Input} (h : Ledger z) :
    Timing z ↔ (∀ a : Job z.1, schedule z a + taskLength (toParent z.1) a = finish z a) ∧
      (∀ a b : Job z.1, Prec z.1 a b → finish z a ≤ schedule z b) := by
  simp only [Timing, every_iff h, List.getD_eq_getElem _ _ (Fin.isLt _), forall_and]
  rfl

private theorem capacity_iff {z : Input} (hl : Ledger z) (hm : z.1.1 = 2)
    (ht : ∀ a : Job z.1, schedule z a + taskLength (toParent z.1) a = finish z a) :
    Capacity z ↔ ∀ u, (running (toParent z.1) (schedule z) u).card ≤ z.1.1 := by
  have hr (a : Job z.1) (u : ℕ) : a ∈ running (toParent z.1) (schedule z) u ↔
      start z a ≤ u ∧ u < finish z a := by
    rw [running, Finset.mem_filter, and_iff_right (Finset.mem_univ _), ht]
    rfl
  simp only [Capacity, every_iff hl, hm, ← not_lt, Finset.two_lt_card_iff, hr]
  constructor
  · rintro hc u ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩
    apply hc a b c (mt Fin.ext hab) (mt Fin.ext hac) (mt Fin.ext hbc)
    unfold Early
    omega
  · intro hc a b c hab hac hbc he
    apply hc (max (start z a) (max (start z b) (start z c)))
    refine ⟨a, b, c, ?_, ?_, ?_, mt (congrArg Fin.val) hab, mt (congrArg Fin.val) hac,
      mt (congrArg Fin.val) hbc⟩ <;> unfold Early at he <;> omega

private theorem cost_eq {i : Inst} (hw : WellFormed i) {σ : Job i → ℕ} {f : ℕ → ℕ}
    (hf : ∀ a : Job i, σ a + taskLength (toParent i) a = f a) :
    weightedCompletionTime (toParent i) σ = ∑ a : Job i, f a := by
  apply Finset.sum_congr rfl
  intro a _
  have hw' : weight (toParent i) a = 1 := hw.2.2.2 _ (List.get_mem _ _)
  rw [hw', mul_one, hf]

private theorem sound {z : Input} (h : Accept z) :
    WellFormed z.1 ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible z.1 := by
  obtain ⟨hl, hf, ho, ht, hc⟩ := h
  have hw := (wellFormed_iff hl).mp ⟨hf, ho⟩
  obtain ⟨he, hp⟩ := (timing_iff hl).mp ht
  refine ⟨hw, schedule z, (capacity_iff hl hf.1 he).mp hc, ?_, ?_⟩
  · intro a b hab
    rw [he]
    exact hp a b hab
  · rw [cost_eq hw he]
    exact hl.bound

/-! ### A short certificate for each feasible schedule -/

private def partialCost (f : ℕ → ℕ) (k : ℕ) := ∑ a ∈ Finset.range k, f a

private def witness (n : ℕ) (s f : ℕ → ℕ) : Cert :=
  (List.range (n + 1), (List.range n).map s, (List.range n).map f,
    (List.range (n + 1)).map (partialCost f))

private theorem valueAt (f : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem witnessLedger {i : Inst} {s f : ℕ → ℕ}
    (hb : partialCost f i.2.1.length ≤ i.2.2.1) : Ledger (i, witness i.2.1.length s f) := by
  simp only [Ledger, witness, total, finish, List.mem_range]
  refine ⟨?_, ⟨_, Nat.lt_succ_self _, rfl, ?_⟩, ?_⟩
  · rw [valueAt _ (Nat.succ_pos _)]
    simp [partialCost]
  · rwa [valueAt _ (Nat.lt_succ_self _)]
  · rintro (_ | a) ha hp
    · omega
    refine ⟨a, by omega, rfl, ?_⟩
    rw [valueAt _ (by omega), valueAt _ (by omega), valueAt _ ha]
    exact (Finset.sum_range_succ f a).symm

private theorem witnessAccept {i : Inst} (hw : WellFormed i) {s f : ℕ → ℕ}
    (he : ∀ a : Job i, s a + taskLength (toParent i) a = f a)
    (hc : ∀ u, (running (toParent i) (fun a => s a) u).card ≤ i.1)
    (hp : ∀ a b : Job i, Prec i a b → f a ≤ s b)
    (hb : partialCost f i.2.1.length ≤ i.2.2.1) : Accept (i, witness i.2.1.length s f) := by
  let z : Input := (i, witness i.2.1.length s f)
  have hl : Ledger z := witnessLedger hb
  have hs : schedule z = fun a : Job i => s a := funext fun a => valueAt s a.isLt
  have hf (a : Job i) : finish z a = f a := valueAt f a.isLt
  have ht (a : Job i) : schedule z a + taskLength (toParent i) a = finish z a := by
    rw [hs, hf, he]
  obtain ⟨fields, order⟩ := (wellFormed_iff hl).mpr hw
  refine ⟨hl, fields, order, (timing_iff hl).mpr ⟨ht, ?_⟩, (capacity_iff hl fields.1 ht).mpr ?_⟩
  · intro a b h
    rw [hf, hs]
    exact hp a b h
  · rw [hs]
    exact hc

private theorem witnessLength {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {s f : ℕ → ℕ} (hs : ∀ a < i.2.1.length, s a ≤ f a)
    (hb : partialCost f i.2.1.length ≤ i.2.2.1) :
    (bitEncode (witness i.2.1.length s f)).length ≤ 24 * (x.length + 1) ^ 2 := by
  have hn := decoded_middle_list_length_le hx
  have hk : i.2.2.1.size ≤ x.length + 1 := by
    have h := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).1
    rw [← natValue h, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
    have := length_frames x
    have := length_frames (afterFrame x)
    have := length_frames (afterFrame (afterFrame x))
    omega
  have hfin (a : ℕ) (ha : a < i.2.1.length) : f a ≤ i.2.2.1 :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)).trans hb
  have hsum (a : ℕ) (ha : a < i.2.1.length + 1) : partialCost f a ≤ i.2.2.1 :=
    (Finset.sum_le_sum_of_subset (f := f) (Finset.range_mono (Nat.le_of_lt_succ ha))).trans hb
  let m := x.length + 1
  have bound (g : ℕ → ℕ) (n : ℕ) (hl : n ≤ m) (hg : ∀ a < n, g a ≤ i.2.2.1) :
      (bitEncode ((List.range n).map g)).length ≤ m * (2 * m + 1) := by
    apply (list_nat_encode_length_le _ m ?_).trans (Nat.mul_le_mul_right _ (by simpa using hl))
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact (Nat.size_le_size (hg a (List.mem_range.mp ha))).trans hk
  have hn' : i.2.1.length + 1 ≤ m := Nat.succ_le_succ hn
  have h₀ := bounded_nat_list_encode_length_le (List.range (i.2.1.length + 1)) m
    (by simpa using hn') (fun a ha => lt_of_lt_of_le (List.mem_range.mp ha) hn')
  have h₁ := bound s _ (Nat.le_of_succ_le hn') fun a ha => (hs a ha).trans (hfin a ha)
  have h₂ := bound f _ (Nat.le_of_succ_le hn') hfin
  have h₃ := bound (partialCost f) _ hn' hsum
  change (delimit (bitEncode (List.range (i.2.1.length + 1))) ++
    (delimit (bitEncode ((List.range i.2.1.length).map s)) ++
    (delimit (bitEncode ((List.range i.2.1.length).map f)) ++
      bitEncode ((List.range (i.2.1.length + 1)).map (partialCost f))))).length ≤ 24 * m ^ 2
  simp only [List.length_append, length_delimit]
  have hm : 1 ≤ m := Nat.succ_pos _
  have hsq : m ≤ m * m := Nat.le_mul_of_pos_right _ hm
  nlinarith

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (h : TwoProcessorTreePrecedenceCompletionTimeFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 24 * (x.length + 1) ^ 2 ∧ Accept (i, c) := by
  obtain ⟨σ, hc, hp, hb⟩ := h
  let s (a : ℕ) := if h : a < i.2.1.length then σ ⟨a, h⟩ else 0
  let f (a : ℕ) := s a + (i.2.1.getD a (0, 0)).1
  have hs (a : Job i) : s a = σ a := by simp [s]
  have he (a : Job i) : s a + taskLength (toParent i) a = f a := by
    rw [show f a = s a + (i.2.1.getD a (0, 0)).1 from rfl, List.getD_eq_getElem _ _ a.isLt]
    rfl
  have he' (a : Job i) : σ a + taskLength (toParent i) a = f a := by rw [← hs, he]
  rw [cost_eq hw he', Fin.sum_univ_eq_sum_range f] at hb
  refine ⟨witness i.2.1.length s f, witnessLength hx (fun _ _ => Nat.le_add_right _ _) hb,
    witnessAccept hw he ?_ ?_ hb⟩
  · rwa [show (fun a : Job i => s a) = σ from funext hs]
  · intro a b hab
    rw [← he', hs]
    exact hp a b hab

/-! ### Guarding the raw verifier and discharging the NP bound -/

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (i, c) := by
  have tests : Tests Accept :=
    testsLedger.and (testsFields.and (testsOrder.and (testsTiming.and testsCapacity)))
  obtain ⟨g, hg, spec⟩ := tests
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have nums := polyDecodable_list polyDecodable_nat
  have dec : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs
      (polyDecodable_prod polyDecodable_nat pairs)))
    (polyDecodable_prod nums (polyDecodable_prod nums (polyDecodable_prod nums nums)))
  let check (x : Bits) := (bitDecode (α := Input) x).isSome && g x
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have pack := polyPack (polyFirstFrame.comp unframe) (polyAfterFrame.comp unframe)
  have raw := IsPolyTime.combine Bool.and (dec _ pack) (pack.comp hg)
  refine ⟨fun q => check (delimit q.1 ++ q.2), polyFromRaw raw ?_, ?_⟩
  · rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
    rfl
  · intro x w
    have hd := decodePacked (Γ := Inst) (α := Cert) x w
    cases hi : bitDecode (α := Inst) x <;> cases hc : bitDecode (α := Cert) w <;>
      simp only [hi, hc] at hd
    · simp [check, hd]
    · simp [check, hd]
    · simp [check, hd]
    · simpa [check, hd] using spec _ _ hd

/-- **TWO-PROCESSOR CHAINS SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME (`P2|chains|∑Cᵢ`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorChainsTotalCompletionTime_mem_NP :
    twoProcessorChainsTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorChainsTotalCompletionTimeDec, hx, spec]
  | some i =>
    simp only [twoProcessorChainsTotalCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hlen,
        (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
