/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests
open TwoProcessorTreePrecedenceCompletionTime hiding WellFormed
open SchedulingToMinimizeWeightedCompletionTime (taskLength running weightedCompletionTime weight)

private abbrev Bits := List Bool
private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Input := Inst × Cert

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

private theorem Checks.every {p : Γ → ℕ → Prop} (hz : Reads z)
    (hp : Checks (fun q : Γ × ℕ => p q.1 q.2)) : Checks (fun x => Every (z x) (p x)) := by
  unfold Every
  apply Checks.all hz.snd.fst
  exact Checks.imp (Decoded.Reads.ltLen Reads.self.snd hz.lift.fst.snd.fst) hp

private theorem Checks.next (hz : Reads z) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => Next (z x) (a x) (b x)) := by
  have e := hz.fst.snd.snd.snd
  unfold Next
  apply Checks.and (Checks.edge e ha hb)
  apply Checks.every hz
  exact ((Checks.edge e.lift ha.lift Reads.self.snd).and
    (Checks.edge e.lift Reads.self.snd hb.lift)).not

private theorem Reads.startAt (hz : Reads z) (ha : Reads a) : Reads (fun x => start (z x) (a x)) :=
  Decoded.Reads.getD hz.snd.snd.fst ha 0

private theorem Reads.endAt (hz : Reads z) (ha : Reads a) : Reads (fun x => finish (z x) (a x)) :=
  Decoded.Reads.getD hz.snd.snd.snd.fst ha 0

private theorem Reads.sumAt (hz : Reads z) (ha : Reads a) : Reads (fun x => total (z x) (a x)) :=
  Decoded.Reads.getD hz.snd.snd.snd.snd ha 0

private theorem Checks.early (hz : Reads z) (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Checks (fun x => Early (z x) (a x) (b x) (c x)) :=
  have s := Reads.startAt hz ha
  (Checks.lt s (Reads.endAt hz ha)).and ((Checks.lt s (Reads.endAt hz hb)).and
    (Checks.lt s (Reads.endAt hz hc)))

end

private theorem testsLedger : Checks Ledger := by
  unfold Ledger
  have z : Reads (fun x : Input => x) := Reads.self
  refine Checks.and (Checks.eq (Reads.sumAt z (Reads.const 0)) (Reads.const 0)) (Checks.and ?_ ?_)
  · apply Checks.any z.snd.fst
    exact (Checks.lengthEq z.lift.fst.snd.fst Reads.self.snd).and
      (Decoded.Reads.le (Reads.sumAt z.lift Reads.self.snd) z.lift.fst.snd.snd.fst)
  · apply Checks.all z.snd.fst
    apply Checks.imp (Checks.lt (Reads.const 0) Reads.self.snd)
    apply Checks.any z.lift.snd.fst
    have w : Reads (fun x : (Input × ℕ) × ℕ => x) := Reads.self
    have h := w.fst.fst
    exact (Checks.eq (Decoded.Reads.add w.snd (Reads.const 1)) w.fst.snd).and
      (Checks.eq (Decoded.Reads.add (Reads.sumAt h w.snd) (Reads.endAt h w.snd))
        (Reads.sumAt h w.fst.snd))

private theorem testsFields : Checks Fields := by
  unfold Fields
  have z : Reads (fun x : Input => x) := Reads.self
  refine Checks.and (Checks.eq z.fst.fst (Reads.const 2))
    (Checks.and (Checks.lt (Reads.const 0) z.fst.snd.snd.fst) (Checks.and ?_ ?_))
  · apply Checks.all z.fst.snd.fst
    exact (Checks.lt (Reads.const 0) Reads.self.snd.fst).and
      (Checks.eq Reads.self.snd.snd (Reads.const 1))
  · apply Checks.all z.fst.snd.snd.snd
    exact Checks.and (Decoded.Reads.ltLen Reads.self.snd.fst z.lift.fst.snd.fst)
      (Decoded.Reads.ltLen Reads.self.snd.snd z.lift.fst.snd.fst)

private theorem testsOrder : Checks OrderCheck := by
  unfold OrderCheck
  apply Checks.and
  · apply Checks.every Reads.self
    exact (Checks.edge Reads.self.fst.fst.snd.snd.snd Reads.self.snd Reads.self.snd).not
  · apply Checks.every Reads.self
    apply Checks.every Reads.self.fst
    apply Checks.every Reads.self.fst.fst
    have w : Reads (fun x : ((Input × ℕ) × ℕ) × ℕ => x) := Reads.self
    have h := w.fst.fst.fst
    have a := w.fst.fst.snd
    have b := w.fst.snd
    have c := w.snd
    have e := h.fst.snd.snd.snd
    exact ((Checks.edge e a b).imp ((Checks.edge e b c).imp (Checks.edge e a c))).and
      (((Checks.next h a b).imp ((Checks.next h a c).imp (Checks.eq b c))).and
        ((Checks.next h b a).imp ((Checks.next h c a).imp (Checks.eq b c))))

private theorem testsTiming : Checks Timing := by
  unfold Timing
  apply Checks.every Reads.self
  have z : Reads (fun x : Input × ℕ => x) := Reads.self
  have job := Reads.fst (Decoded.Reads.getD z.fst.fst.snd.fst z.snd (0, 0))
  apply Checks.and (Checks.eq (Decoded.Reads.add (Reads.startAt z.fst z.snd) job)
    (Reads.endAt z.fst z.snd))
  apply Checks.every z.fst
  exact (Checks.edge z.lift.fst.fst.snd.snd.snd z.lift.snd Reads.self.snd).imp
    (Decoded.Reads.le (Reads.endAt z.lift.fst z.lift.snd) (Reads.startAt z.lift.fst Reads.self.snd))

private theorem testsCapacity : Checks Capacity := by
  unfold Capacity
  apply Checks.every Reads.self
  apply Checks.every Reads.self.fst
  apply Checks.every Reads.self.fst.fst
  have w : Reads (fun x : ((Input × ℕ) × ℕ) × ℕ => x) := Reads.self
  have h := w.fst.fst.fst
  have a := w.fst.fst.snd
  have b := w.fst.snd
  have c := w.snd
  exact (Checks.eq a b).not.imp ((Checks.eq a c).not.imp ((Checks.eq b c).not.imp
    ((Checks.early h a b c).and ((Checks.early h b c a).and (Checks.early h c a b))).not))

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
    have he : decodeNat (firstFrame (afterFrame (afterFrame x))) = i.2.2.1 := Option.some.inj h
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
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
  change _ ≤ 24 * m ^ 2
  simp only [witness, length_bitEncode_prod]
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

/-- **TWO-PROCESSOR CHAINS SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME (`P2|chains|∑Cᵢ`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorChainsTotalCompletionTime_mem_NP :
    twoProcessorChainsTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have nums := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod pairs (polyDecodable_prod polyDecodable_nat pairs))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod nums (polyDecodable_prod nums (polyDecodable_prod nums nums))
  have tests : Checks Accept :=
    testsLedger.and (testsFields.and (testsOrder.and (testsTiming.and testsCapacity)))
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i)
    (check := fun i c => Accept (i, c)) hi hc (Polynomial.C 24 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) tests (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [twoProcessorChainsTotalCompletionTimeDec, hx]
  · obtain ⟨c, hlen, ha⟩ := complete hx hg.1 hg.2
    exact ⟨c, ha, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
