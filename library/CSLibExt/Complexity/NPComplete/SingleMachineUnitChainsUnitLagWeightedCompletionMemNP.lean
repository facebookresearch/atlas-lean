/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted completion time for unit jobs in chains with unit lags on one machine is in NP

Keep only the time slots at which a job starts or finishes. This preserves both strict
order and gaps of at least two, even for jobs of weight zero. The certificate supplies
indices for bounded loops, the compressed starts and the successive partial sums. The
verifier checks local equations using binary addition and multiplication.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open DecodedInputTests
open SingleMachineChainsTimeLagMakespan (SingleMachineChainsTimeLagMakespanInstance)
open Finset

private abbrev Inst := SingleMachineChainsTimeLagMakespanInstance
private abbrev Bits := List Bool

-- Closure under successor up to the length makes the loop exhaustive. No bound on the
-- numeric value of an untrusted index is needed to run the loop.
private def visit (u l : List ℕ) (P : ℕ → Prop) : Prop :=
  0 ∈ u ∧ ∀ j ∈ u, j < l.length → j + 1 ∈ u ∧ P j

private theorem visit.sound {u l : List ℕ} {P : ℕ → Prop} (h : visit u l P) :
    ∀ j < l.length, P j :=
  ((Decoded.every_iff u l.length P).mpr h).2

private theorem visit.range {n : ℕ} {l : List ℕ} {P : ℕ → Prop} (hl : l.length ≤ n)
    (h : ∀ j < l.length, P j) : visit (List.range (n + 1)) l P := by
  exact ⟨List.mem_range.mpr (by omega), fun j _ hj =>
    ⟨List.mem_range.mpr (by omega), h j hj⟩⟩

private def distinct (u l a : List ℕ) : Prop :=
  visit u l fun j => visit u l fun k => a.getD j 0 = a.getD k 0 → j = k

-- Here `f` is the concatenation of the chains `cs`. The initial subtotal need not
-- equal zero: a positive offset only makes the budget test stricter.
private def check (w f : List ℕ) (cs : List (List ℕ)) (lag K : ℕ) (u s t : List ℕ) : Prop :=
  lag = 1 ∧ distinct u f f ∧ (∀ j ∈ f, j < w.length) ∧ distinct u w s ∧
  (∀ c ∈ cs, visit u c fun k => k + 1 < c.length →
    s.getD (c.getD k 0) 0 + 2 ≤ s.getD (c.getD (k + 1) 0) 0) ∧
  visit u w fun j =>
    t.getD j 0 + w.getD j 0 * (s.getD j 0 + 1) = t.getD (j + 1) 0 ∧ t.getD (j + 1) 0 ≤ K

private theorem sound {i : Inst} {u s t : List ℕ}
    (h : check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2 u s t) :
    WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i := by
  obtain ⟨hl, hd, hb, hs, hc, ht⟩ := h
  refine ⟨⟨⟨List.nodup_iff_injective_getElem.mpr ?_, hb⟩, hl⟩, fun j => s.getD j 0,
    ⟨?_, fun _ _ hlt => hlt⟩, ?_, ?_⟩
  · intro a b he
    apply Fin.ext
    apply (hd.sound a a.isLt).sound b b.isLt
    rwa [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
  · exact fun a b he => Fin.ext ((hs.sound a a.isLt).sound b b.isLt he)
  · intro c hmem k hk
    rw [hl]
    exact (hc c hmem).sound k (by omega) hk
  · have aux : ∀ n ≤ i.1.length,
        (∑ j ∈ Finset.range n, weight i j * (s.getD j 0 + 1)) ≤ t.getD n 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ← (ht.sound n hn).1]
        exact Nat.add_le_add_right (ih (by omega)) _
    cases hn : i.1.length with
    | zero => simp
    | succ n => exact (aux _ (by omega)).trans (ht.sound n (by omega)).2

-- Counting retained slots strictly before a time never increases it.
private theorem compress (n : ℕ) (S : ℕ → ℕ) :
    ∃ R : ℕ → ℕ, (∀ j, R j ≤ 2 * n) ∧ (∀ j, R j ≤ S j) ∧
      (∀ j < n, ∀ k, S j < S k → R j < R k) ∧
      ∀ j < n, ∀ k, S j + 2 ≤ S k → R j + 2 ≤ R k := by
  let A := (Finset.range n).image S ∪ (Finset.range n).image (fun j => S j + 1)
  let r := fun t => (A.filter (· < t)).card
  have step {a b : ℕ} (ha : a ∈ A) (hab : a < b) : r a < r b := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab⟩,
      fun h => (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨ha, hab⟩))).2⟩
  have keep (j) (hj : j < n) : S j ∈ A :=
    mem_union_left _ (mem_image_of_mem S (mem_range.mpr hj))
  refine ⟨fun j => r (S j), fun j => ?_, fun j => ?_, fun j hj _ => step (keep j hj), ?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    simpa [two_mul] using Nat.add_le_add
      (card_image_le (s := Finset.range n) (f := S))
      (card_image_le (s := Finset.range n) (f := fun j => S j + 1))
  · exact (card_le_card (t := Finset.range (S j)) fun _ h =>
      mem_range.mpr (mem_filter.mp h).2).trans (card_range _).le
  · intro j hj k h
    have he : S j + 1 ∈ A := mem_union_right _ (mem_image_of_mem (fun j => S j + 1)
      (mem_range.mpr hj))
    exact Nat.lt_of_le_of_lt (step (keep j hj) (Nat.lt_succ_self _)) (step he h)

private def column (n : ℕ) (g : ℕ → ℕ) := (List.range n).map g

private theorem entry {j n : ℕ} (g : ℕ → ℕ) (h : j < n) : (column n g).getD j 0 = g j := by
  rw [column, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i) :
    ∃ s t : ℕ → ℕ, (∀ j, s j ≤ 2 * i.1.length) ∧ (∀ j ≤ i.1.length, t j ≤ i.2.2.2) ∧
      check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2 (List.range (i.1.length + 1))
        (column i.1.length s) (column (i.1.length + 1) t) := by
  obtain ⟨S, hS, hc, hK⟩ := hf
  obtain ⟨s, hs, hle, hstrict, hgap⟩ := compress i.1.length S
  let t := fun n => ∑ j ∈ Finset.range n, weight i j * (s j + 1)
  have ht (j) (hj : j ≤ i.1.length) : t j ≤ i.2.2.2 :=
    (sum_le_sum_of_subset (range_mono hj)).trans ((sum_le_sum fun k _ =>
      Nat.mul_le_mul_left (weight i k) (Nat.add_le_add_right (hle k) 1)).trans hK)
  have hlen : i.2.1.flatten.length ≤ i.1.length := by
    simpa using hw.1.1.length_le_of_subset (l₂ := List.range i.1.length)
      (fun j hj => List.mem_range.mpr (hw.1.2 j hj))
  refine ⟨s, t, hs, ht, hw.2, visit.range hlen fun j hj => visit.range hlen fun k hk => ?_,
    hw.1.2, visit.range le_rfl fun j hj => visit.range le_rfl fun k hk => ?_, ?_,
    visit.range le_rfl fun j hj => ?_⟩
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact fun h => congrArg Fin.val (List.nodup_iff_injective_getElem.mp hw.1.1
      (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) h)
  · rw [entry s hj, entry s hk]
    intro h
    rcases lt_trichotomy (S j) (S k) with hl | he | hg
    · exact ((hstrict j hj k hl).ne h).elim
    · exact congrArg Fin.val (hS.1 (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) he)
    · exact ((hstrict k hk j hg).ne h.symm).elim
  · intro c hm
    refine visit.range ((List.sublist_flatten_of_mem hm).length_le.trans hlen) fun k hk h => ?_
    have hj (a) (ha : a < c.length) : c.getD a 0 < i.1.length := by
      rw [List.getD_eq_getElem _ _ ha]
      exact hw.1.2 _ (List.mem_flatten.mpr ⟨c, hm, List.getElem_mem ha⟩)
    rw [entry s (hj k hk), entry s (hj _ h)]
    apply hgap _ (hj k hk)
    simpa only [hw.2] using hc c hm k h
  · rw [entry s hj, entry t (by omega), entry t (by omega)]
    exact ⟨(sum_range_succ _ j).symm, ht _ hj⟩

/-! ### Polynomial-time checks on decoded columns -/

private abbrev Cert := List ℕ × List ℕ × List ℕ

private def checked (i : Inst) (c : Cert) : Prop :=
  check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2 c.1 c.2.1 c.2.2

variable {α : Type} [eα : BitstringEncoding α] {u l : α → List ℕ}

private theorem loop (hu : Reads u) (hl : Reads l) {R : α → ℕ → Prop}
    (hr : Checks fun z : α × ℕ => R z.1 z.2) :
    Checks fun z => visit (u z) (l z) (R z) := by
  simp only [visit, ← Decoded.every_iff]
  exact Decoded.Test.every hu (Decoded.Readable.len hl) hr

private theorem polyDistinct {v : α → List ℕ} (hu : Reads u) (hl : Reads l) (hv : Reads v) :
    Checks fun z => distinct (u z) (l z) (v z) := by
  unfold distinct
  apply loop hu hl
  apply loop hu.lift hl.lift
  apply Checks.imp _ (Checks.eq Reads.self.fst.snd Reads.self.snd)
  exact Checks.eq (Decoded.Readable.get hv.lift.lift Reads.self.fst.snd 0)
    (Decoded.Readable.get hv.lift.lift Reads.self.snd 0)

private theorem polyCheck : Checks (fun z : Inst × Cert => checked z.1 z.2) := by
  have h : Reads (fun z : Inst × Cert => z) := Reads.self
  have w := h.fst.fst
  have cs := h.fst.snd.fst
  have u := h.snd.fst
  have s := h.snd.snd.fst
  have t := h.snd.snd.snd
  have f : Reads (fun z : Inst × Cert => z.1.2.1.flatten) := by
    obtain ⟨F, hF, eF⟩ := cs
    obtain ⟨C, hC, eC⟩ := polyCanonical_list (polyCanonical_list polyCanonical_nat)
    obtain ⟨G, hG, eG⟩ := PolyRaw.flatten (β := ℕ)
    refine ⟨_, (hF.comp hC).comp hG, fun hx => ?_⟩
    simp only [Function.comp_apply, eC _ _ (eF hx), eG, bitDecode_bitEncode]
  unfold checked check
  apply Checks.and (Checks.eq h.fst.snd.snd.fst (Reads.const 1))
  apply Checks.and (polyDistinct u f f)
  apply Checks.and
  · apply Checks.all f
    exact Checks.lt Reads.self.snd (Decoded.Readable.len w.lift)
  apply Checks.and (polyDistinct u w s)
  apply Checks.and
  · apply Checks.all cs
    apply loop u.lift Reads.self.snd
    have c : Reads (fun z : ((Inst × Cert) × List ℕ) × ℕ => z.1.2) := Reads.self.fst.snd
    have j : Reads (fun z : ((Inst × Cert) × List ℕ) × ℕ => z.2) := Reads.self.snd
    have next := Decoded.Readable.add j (.const 1)
    apply Checks.imp (Decoded.Test.lt next (Decoded.Readable.len c))
    exact Decoded.Test.le
      ((Decoded.Readable.get s.lift.lift (Decoded.Readable.get c j 0) 0).add (.const 2))
      (Decoded.Readable.get s.lift.lift (Decoded.Readable.get c next 0) 0)
  · apply loop u w
    have j : Reads (fun z : (Inst × Cert) × ℕ => z.2) := Reads.self.snd
    have next := Decoded.Readable.add j (.const 1)
    have cost : Reads (fun z : (Inst × Cert) × ℕ =>
        z.1.1.1.getD z.2 0 * (z.1.2.2.1.getD z.2 0 + 1)) := by
      obtain ⟨W, hW, eW⟩ := Decoded.Readable.get w.lift j 0
      obtain ⟨S, hS, eS⟩ := (Decoded.Readable.get s.lift j 0).add (.const 1)
      refine ⟨_, polyEncodeMul hW hS, fun hx => ?_⟩
      rw [Option.some.inj (eW _ _ hx), Option.some.inj (eS _ _ hx)]
      exact bitDecode_bitEncode _
    have subtotal := Decoded.Readable.get t.lift next 0
    exact (Checks.eq ((Decoded.Readable.get t.lift j 0).add cost) subtotal).and
      (Decoded.Test.le subtotal h.fst.snd.snd.snd.lift)

-- The examples also evaluate the check on individual columns, defaulting malformed ones to [].
private def values (x : Bits) := (bitDecode (α := List ℕ) x).getD []

private theorem values_eq {x : Bits} {l : List ℕ} (h : bitDecode x = some l) : values x = l := by
  simp [values, h]

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Inst) q.1 with
  | none => false
  | some i => decide (checked i (values (firstFrame q.2), values (firstFrame (afterFrame q.2)),
      values (afterFrame (afterFrame q.2))))

private theorem verify_iff {x : Bits} {i : Inst} (h : bitDecode x = some i) (c : Bits) :
    verify (x, c) = true ↔ check i.1 i.2.1.flatten i.2.1 i.2.2.1 i.2.2.2
      (values (firstFrame c)) (values (firstFrame (afterFrame c)))
      (values (afterFrame (afterFrame c))) := by
  classical
  simp only [verify, h]
  exact decide_eq_true_iff

/-! ### Bounding the witness -/

private def cert (n : ℕ) (s t : ℕ → ℕ) : Cert :=
  (List.range (n + 1), column n s, column (n + 1) t)

private theorem short {x : Bits} {i : Inst} (h : bitDecode x = some i) {s t : ℕ → ℕ}
    (hs : ∀ j, s j ≤ 2 * i.1.length) (ht : ∀ j ≤ i.1.length, t j ≤ i.2.2.2) :
    (bitEncode (cert i.1.length s t)).length ≤
      5 * ((x.length + 1) * (4 * (x.length + 1) + 1)) + 2 := by
  have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) h
  have hk : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨w, cs, lag, K⟩ := i
    have hd := (decode_pair_fields (decode_pair_fields (decode_pair_fields h).2).2).2
    have he := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame x)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      show decodeNat _ = K from Option.some.inj hd, BinaryNatEncoding.length_encodeNat] at he
    exact he.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le x))) 1)
  have bound (l : List ℕ) (hl : l.length ≤ x.length + 1)
      (ha : ∀ a ∈ l, a.size ≤ 2 * (x.length + 1)) :
      (bitEncode l).length ≤ (x.length + 1) * (4 * (x.length + 1) + 1) := by
    exact (list_nat_encode_length_le l _ ha).trans (Nat.mul_le_mul hl (by omega))
  have hu := bound (List.range (i.1.length + 1)) (by simp; omega) (by
    intro a ha
    have := List.mem_range.mp ha
    exact (size_le_self a).trans (by omega))
  have hv := bound (column i.1.length s) (by simp [column]; omega) (by
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact (size_le_self (s j)).trans ((hs j).trans (by omega)))
  have hw := bound (column (i.1.length + 1) t) (by simp [column]; omega) (by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (ht j (Nat.le_of_lt_succ (List.mem_range.mp hj)))).trans (by omega))
  simp only [cert, length_bitEncode_prod]
  omega

/-- **`1|chains(1);p_i=1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem singleMachineUnitChainsUnitLagWeightedCompletion_mem_NP :
    singleMachineUnitChainsUnitLagWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  let B : Polynomial ℕ := Polynomial.X + 1
  have l := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable Inst := polyDecodable_prod l (polyDecodable_prod (polyDecodable_list l)
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hc : PolyDecodable Cert := polyDecodable_prod l (polyDecodable_prod l l)
  refine mem_NP_of_checks (check := checked)
    (good := fun i => WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i)
    hi hc (5 * (B * (4 * B + 1)) + 2) (fun x => ?_) polyCheck (fun _ _ h => sound h)
    (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, hx]
  · obtain ⟨s, t, hs, ht, h⟩ := complete hg.1 hg.2
    exact ⟨cert i.1.length s t, h, by simpa [B] using short hx hs ht⟩

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
