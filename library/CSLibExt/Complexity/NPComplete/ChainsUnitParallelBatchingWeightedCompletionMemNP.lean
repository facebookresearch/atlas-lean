/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# NP membership for unit parallel batching with chains

Rank the occupied slots to remove idle time, and number the jobs in each slot injectively
below the capacity. To verify the weighted cost without multiplying binary numbers, the
certificate lists one copy of a job's weight per unit of its completion time. The target
field of the PARTITION reduction computes both the row sums and their grand total.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

open MetaMathlibExt BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open TwoProcessorTreePrecedenceCompletionTime (Task Prec toParent IsInTree IsOutTree
  TwoProcessorTreePrecedenceCompletionTimeInstance TwoProcessorTreePrecedenceCompletionTimeFeasible)
open SchedulingToMinimizeWeightedCompletionTime (weight running taskLength weightedCompletionTime)

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Row := ℕ × ℕ × List ℕ

-- Job count, indices to quantify over, rows in job order and the cost of each job.
-- The verifier checks coverage rather than trusting the order or uniqueness of the indices.
private abbrev Cert := ℕ × List ℕ × List Row × List ℕ

/-! ### The verifier on decoded inputs -/

private def Covers (n : ℕ) (js : List ℕ) : Prop :=
  0 ∈ js ∧ ∀ j ∈ js, j < n ∧ (j + 1 < n → j + 1 ∈ js)

private def Direct (js : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a, b) ∈ es ∧ ∀ d ∈ js, ¬ ((a, d) ∈ es ∧ (d, b) ∈ es)

private def Chains (js : List ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ js, ¬ (a, a) ∈ es) ∧
    ∀ a ∈ js, ∀ b ∈ js, ∀ d ∈ js,
      ((a, b) ∈ es → (b, d) ∈ es → (a, d) ∈ es) ∧
      (Direct js es a b → Direct js es a d → b = d) ∧
      (Direct js es b a → Direct js es d a → b = d)

-- A row holds the start, the position within the batch and the weight copies.
private def row (c : Cert) (a : ℕ) : Row := c.2.2.1.getD a (0, 0, [])

private def Valid (i : Inst) (c : Cert) : Prop :=
  i.2.1.length = c.1 ∧ Covers c.1 c.2.1 ∧ 0 < i.1 ∧ i.1 < c.1 ∧
  (∀ p ∈ i.2.1, p.1 = 1) ∧ (∀ p ∈ i.2.2.2, p.1 < c.1 ∧ p.2 < c.1) ∧
  Chains c.2.1 i.2.2.2 ∧ c.2.2.2.length = c.1 ∧ ¬ i.2.2.1 < c.2.2.2.sum ∧
  ∀ a ∈ c.2.1,
    (row c a).2.1 < i.1 ∧ (row c a).2.2.length = (row c a).1 + 1 ∧
    (∀ w ∈ (row c a).2.2, w = (i.2.1.getD a (0, 0)).2) ∧
    (row c a).2.2.sum = c.2.2.2.getD a 0 ∧
    ∀ b ∈ c.2.1, ((a, b) ∈ i.2.2.2 → (row c a).1 < (row c b).1) ∧
      ((row c a).1 = (row c b).1 → (row c a).2.1 = (row c b).2.1 → a = b)

private theorem checksValid : Checks (fun q : Inst × Cert => Valid q.1 q.2) := by
  simp only [Valid, Covers, Chains, Direct, row]
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.edge
    | apply Checks.mem
    | apply Checks.lengthEq
    | apply Checks.lt
    | apply Checks.eq
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.total
    | apply Decoded.Reads.add
    | apply Reads.const

/-! ### Correctness of the checks -/

private theorem Covers.forall_iff {n : ℕ} {js : List ℕ} (h : Covers n js) (P : ℕ → Prop) :
    (∀ j ∈ js, P j) ↔ ∀ j : Fin n, P j := by
  rw [Fin.forall_iff]
  refine ⟨fun hp j hj => hp j ?_, fun hp j hj => hp j (h.2 j hj).1⟩
  induction j with
  | zero => exact h.1
  | succ j ih => exact (h.2 j (ih (by omega))).2 hj

private theorem chains_iff {i : Inst} {js : List ℕ} (h : Covers i.2.1.length js) :
    Chains js i.2.2.2 ↔ IsStrictOrder (Task i) (Prec i) ∧ IsInTree i ∧ IsOutTree i := by
  simp only [Chains, Direct, h.forall_iff, ← Fin.ext_iff]
  constructor
  · rintro ⟨hir, hc⟩
    exact ⟨@IsStrictOrder.mk _ _ ⟨hir⟩ ⟨fun a b d => (hc a b d).1⟩,
      fun a b d => (hc a b d).2.1, fun a b d => (hc a b d).2.2⟩
  · rintro ⟨ho, hin, hout⟩
    exact ⟨ho.toIrrefl.irrefl, fun a b d => ⟨ho.toIsTrans.trans a b d, hin a b d, hout a b d⟩⟩

private theorem unit_length {i : Inst} (h : WellFormed i) (a : Task i) :
    taskLength (toParent i) a = 1 := h.1.2.1 _ (List.get_mem _ a)

private theorem running_iff {i : Inst} (h : WellFormed i) (s : Task i → ℕ) (u : ℕ)
    (a : Task i) : a ∈ running (toParent i) s u ↔ s a = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unit_length h]
  omega

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨n, js, rows, costs⟩ := c
  obtain ⟨hn, hc, hm, hn', hj, he, hch, hl, hk, hr⟩ := h
  dsimp only at hn hc hn' he hch hl hk hr
  subst n
  have hw : WellFormed i := ⟨⟨rfl, hj, he, (chains_iff hc).mp hch⟩, hm, hn'⟩
  simp only [hc.forall_iff] at hr
  let r := row (i.2.1.length, js, rows, costs)
  let s : Task i → ℕ := fun a => (r a).1
  refine ⟨hw, s, fun u => ?_, fun a b hab => ?_, ?_⟩
  · rw [← Finset.card_range i.1]
    refine Finset.card_le_card_of_injOn (fun a => (r a).2.1)
      (fun a _ => Finset.mem_range.mpr (hr a).1) ?_
    intro a ha b hb hab
    have heq := ((running_iff hw s u a).mp ha).trans ((running_iff hw s u b).mp hb).symm
    exact Fin.ext (((hr a).2.2.2.2 b).2 heq hab)
  · rw [unit_length hw]
    exact ((hr a).2.2.2.2 b).1 hab
  · have hcost : costs = List.ofFn (fun a : Task i =>
        (s a + taskLength (toParent i) a) * weight (toParent i) a) := by
      apply List.ext_getElem (by simpa using hl)
      intro a ha ha'
      let t : Task i := ⟨a, hl ▸ ha⟩
      obtain ⟨_, hlen, hwts, hsum, _⟩ := hr t
      have hrep := List.eq_replicate_iff.mpr ⟨hlen, hwts⟩
      rw [hrep, List.sum_replicate, smul_eq_mul, List.getD_eq_getElem _ _ t.isLt,
        List.getD_eq_getElem _ _ (show t.val < costs.length from ha)] at hsum
      rw [List.getElem_ofFn, unit_length hw]
      exact hsum.symm
    rw [hcost, List.sum_ofFn] at hk
    exact le_of_not_gt hk

-- A slot assignment needs one distinct position per simultaneous job.
private def Placed (i : Inst) (s p : Task i → ℕ) : Prop :=
  (∀ a, s a < i.2.1.length) ∧ (∀ a, p a < i.1) ∧
  (∀ a b, s a = s b → p a = p b → a = b) ∧
  (∀ a b, Prec i a b → s a < s b) ∧ weightedCompletionTime (toParent i) s ≤ i.2.2.1

private theorem place {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorTreePrecedenceCompletionTimeFeasible i) : ∃ s p, Placed i s p := by
  classical
  obtain ⟨σ, hcap, hprec, hcost⟩ := hf
  let times := Finset.univ.image σ
  let before (a : Task i) := times.filter (· < σ a)
  let s (a : Task i) := (before a).card
  have ht (a : Task i) : σ a ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hs (a b : Task i) (h : σ a < σ b) : s a < s b := by
    apply Finset.card_lt_card
    refine ⟨fun t ht' => ?_, fun hsub => ?_⟩
    · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ht'
      exact Finset.mem_filter.mpr ⟨hm, hl.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ht a, h⟩))).2
  let slots := running (toParent i) σ
  have hm (a : Task i) : a ∈ slots (σ a) := (running_iff hw σ _ a).mpr rfl
  let pos (u : ℕ) (a : slots u) := (slots u).equivFin a
  let p (a : Task i) := (pos (σ a) ⟨a, hm a⟩).val
  refine ⟨s, p, fun a => ?_, fun a => (pos (σ a) ⟨a, hm a⟩).isLt.trans_le (hcap _),
    fun a b he hp => ?_, fun a b hab => hs a b ?_, le_trans ?_ hcost⟩
  · have hlt : before a ⊂ times := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (ht a))).2⟩
    exact (Finset.card_lt_card hlt).trans_le
      (Finset.card_image_le.trans (by simp [TwoProcessorTreePrecedenceCompletionTime.Task]))
  · have heq : σ a = σ b := by
      rcases lt_trichotomy (σ a) (σ b) with h | h | h
      · exact (ne_of_lt (hs a b h) he).elim
      · exact h
      · exact (ne_of_lt (hs b a h) he.symm).elim
    have inj (u v : ℕ) (hu : a ∈ slots u) (hv : b ∈ slots v) (e : u = v)
        (eq : (pos u ⟨a, hu⟩).val = (pos v ⟨b, hv⟩).val) : a = b := by
      subst v
      exact congrArg Subtype.val ((slots u).equivFin.injective (Fin.ext eq))
    exact inj _ _ (hm a) (hm b) heq hp
  · have hab' := hprec a b hab
    rw [unit_length hw] at hab'
    exact hab'
  · apply Finset.sum_le_sum
    intro a _
    have hle : s a ≤ σ a := by
      rw [← Finset.card_range (σ a)]
      exact Finset.card_le_card fun t ht' => Finset.mem_range.mpr (Finset.mem_filter.mp ht').2
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hle _)

private def entry (i : Inst) (s p : Task i → ℕ) (a : Task i) : Row :=
  (s a, p a, List.replicate (s a + 1) (weight (toParent i) a))

private def cost (i : Inst) (s : Task i → ℕ) (a : Task i) : ℕ :=
  (s a + 1) * weight (toParent i) a

private def certificate (i : Inst) (s p : Task i → ℕ) : Cert :=
  (i.2.1.length, List.range i.2.1.length, List.ofFn (entry i s p), List.ofFn (cost i s))

private theorem total {i : Inst} (hw : WellFormed i) (s : Task i → ℕ) :
    (List.ofFn (cost i s)).sum = weightedCompletionTime (toParent i) s := by
  simp only [List.sum_ofFn, weightedCompletionTime, unit_length hw, cost]

private theorem complete {i : Inst} (hw : WellFormed i) {s p : Task i → ℕ} (hp : Placed i s p) :
    Valid i (certificate i s p) := by
  have hc : Covers i.2.1.length (List.range i.2.1.length) :=
    ⟨List.mem_range.mpr (hw.2.1.trans hw.2.2), fun _ h => ⟨List.mem_range.mp h, List.mem_range.mpr⟩⟩
  have hr (a : Task i) : row (certificate i s p) a = entry i s p a := by
    simp [row, certificate, List.getD, a.isLt]
  refine ⟨rfl, hc, hw.2.1, hw.2.2, hw.1.2.1, hw.1.2.2.1, (chains_iff hc).mpr hw.1.2.2.2,
    List.length_ofFn, not_lt.mpr ((total hw s).le.trans hp.2.2.2.2), ?_⟩
  have hjs : (certificate i s p).2.1 = List.range i.2.1.length := rfl
  simp only [hjs, hc.forall_iff, hr]
  intro a
  refine ⟨hp.2.1 a, List.length_replicate, ?_, ?_, ?_⟩
  · intro w h
    rw [List.getD_eq_getElem _ _ a.isLt]
    exact (List.mem_replicate.mp h).2
  · simp [entry, certificate, List.getD, a.isLt, List.sum_replicate, cost]
  · intro b
    exact ⟨hp.2.2.2.1 a b, fun h e => congrArg Fin.val (hp.2.2.1 a b h e)⟩

/-! ### Size of a packed schedule -/

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) {s p : Task i → ℕ} (hp : Placed i s p) :
    (bitEncode (certificate i s p)).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hsize := (size_le_self _).trans hn
  have hk : i.2.2.1.size ≤ x.length + 1 := by
    obtain ⟨m, r, rfl, _, h₁⟩ := decoded_pair_parts hx
    obtain ⟨j, t, rfl, _, h₂⟩ := decoded_pair_parts h₁
    obtain ⟨k, e, rfl, h₃, _⟩ := decoded_pair_parts h₂
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj h₃] at h
    refine h.trans ?_
    simp only [List.length_append, length_delimit]
    omega
  have hcost (a : Task i) : (cost i s a).size ≤ x.length + 1 := by
    have hc : cost i s a ≤ (List.ofFn (cost i s)).sum :=
      List.le_sum_of_mem (List.mem_ofFn.mpr ⟨a, rfl⟩)
    rw [total hw] at hc
    exact (Nat.size_le_size (hc.trans hp.2.2.2.2)).trans hk
  have hj := bounded_nat_list_encode_length_le (List.range i.2.1.length) i.2.1.length
    (by simp) (fun _ h => List.mem_range.mp h)
  have hc := list_nat_encode_length_le (List.ofFn (cost i s)) (x.length + 1)
    (List.forall_mem_ofFn_iff.mpr hcost)
  have hrow (a : Task i) : (bitEncode (entry i s p a)).length ≤
      4 * x.length + 2 + x.length * (2 * (x.length + 1) + 1) := by
    have h₁ := (Nat.size_le_size (hp.1 a).le).trans hsize
    have h₂ := (Nat.size_le_size ((hp.2.1 a).trans hw.2.2).le).trans hsize
    have h₃ : (weight (toParent i) a).size ≤ x.length + 1 :=
      (Nat.size_le_size (Nat.le_mul_of_pos_left _ (Nat.succ_pos (s a)))).trans (hcost a)
    have h₄ := list_nat_encode_length_le (List.replicate (s a + 1) (weight (toParent i) a))
      (x.length + 1) (fun _ h => (List.mem_replicate.mp h).2 ▸ h₃)
    rw [List.length_replicate] at h₄
    have h₅ := h₄.trans (Nat.mul_le_mul_right _ ((hp.1 a).trans_le hn : s a + 1 ≤ x.length))
    simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hr := length_bitEncode_list_le (l := List.ofFn (entry i s p))
    (List.forall_mem_ofFn_iff.mpr hrow)
  rw [List.length_ofFn] at hc hr
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hj' := hj.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1))
  have hr' := hr.trans (Nat.mul_le_mul_right _ hn)
  have hc' := hc.trans (Nat.mul_le_mul_right _ hn)
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingWeightedCompletion_mem_NP :
    chainsUnitParallelBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Inst :=
    polyDecodable_prod hn (polyDecodable_prod pairs (polyDecodable_prod hn pairs))
  have ns := polyDecodable_list hn
  have rows := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn ns))
  have hc : PolyDecodable Cert :=
    polyDecodable_prod hn (polyDecodable_prod ns (polyDecodable_prod rows ns))
  refine mem_NP_of_checks (good := fun i =>
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i)
    hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checksValid (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [chainsUnitParallelBatchingWeightedCompletionDec, hx]
  · obtain ⟨s, p, hp⟩ := place h.1 h.2
    exact ⟨certificate i s p, complete h.1 hp, by simpa using short hx h.1 hp⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
