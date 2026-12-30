/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import Mathlib.Data.List.Range

/-!
# Two processors, chains and a unit resource: membership in NP

The certificate supplies the task count, the increasing list of all indices, and the start
times in task order. Checking adjacent indices, including a final sentinel equal to the task
count, lets us use frame loops to quantify over tasks. We never enumerate the binary deadline:
a processor overload has three simultaneous witnesses and a resource overload has two.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource

open MetaMathlibExt BitstringEncoding Computability
open DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceFeasible)

/-! ### Certifying the index list -/

private theorem Reads.range {Γ : Type} [BitstringEncoding Γ] {f : Γ → List ℕ} {g : Γ → ℕ}
    (hf : Reads f) (hg : Reads g) : Checks (fun v => f v = List.range (g v)) := by
  -- The raw count-up check requires a positive count; handle the empty list separately.
  have empty := (Checks.eq hg (Reads.const 0)).and (Checks.lengthEq hf (Reads.const 0))
  have pos : Checks (fun v => 0 < g v ∧ f v = List.range (g v)) := by
    obtain ⟨_, ha, sa⟩ := hf
    obtain ⟨_, hb, sb⟩ := hg
    refine ⟨_, ListChecks.polyIsRangeRaw ha hb, fun hx => ?_⟩
    rw [ListChecks.isRangeRaw_eq (sa hx) (sb hx), ListChecks.isRange_eq_true_iff]
  have he (xs : List ℕ) (n : ℕ) :
      (n = 0 ∧ xs.length = 0 ∨ 0 < n ∧ xs = List.range n) ↔ xs = List.range n := by
    cases n <;> simp
  simpa only [he] using empty.or pos

/-! ### The finite checks -/

private abbrev Instance := PrecedenceResourceSchedulingInstance
private abbrev Cert := ℕ × List ℕ × List ℕ

private def shape (i : Instance) (n : ℕ) : Prop :=
  i.1.2.2.2.1.length = n ∧ i.1.1 = 2 ∧ i.1.2.1 = 1 ∧ i.1.2.2.1.length = 1 ∧
    bound i.1 0 = 1 ∧ (∀ r ∈ i.1.2.2.2.1, r.length = 1 ∧ r.getD 0 0 < 2) ∧
    0 < i.1.2.2.2.2 ∧ ∀ p ∈ i.2, p.1 < n ∧ p.2 < n

private def cover (i : Instance) (ids : List ℕ) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ ∀ c ∈ ids, ¬ ((a, c) ∈ i.2 ∧ (c, b) ∈ i.2)

private def orderCheck (i : Instance) (ids : List ℕ) : Prop :=
  (∀ a ∈ ids, (a, a) ∉ i.2) ∧ ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids,
    ((a, b) ∈ i.2 → (b, c) ∈ i.2 → (a, c) ∈ i.2) ∧
    (cover i ids a b → cover i ids a c → b = c) ∧
    (cover i ids b a → cover i ids c a → b = c)

private def slotCheck (i : Instance) (ids times : List ℕ) : Prop :=
  (∀ a ∈ ids, times.getD a 0 < i.1.2.2.2.2) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, (a, b) ∈ i.2 → times.getD a 0 < times.getD b 0) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, times.getD a 0 = times.getD b 0 →
    (i.1.2.2.2.1.getD a []).getD 0 0 = 1 → (i.1.2.2.2.1.getD b []).getD 0 0 = 1 → a = b) ∧
  ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, times.getD a 0 = times.getD b 0 →
    times.getD a 0 = times.getD c 0 → a = b ∨ a = c ∨ b = c

private def check (v : Instance × Cert) : Prop :=
  shape v.1 v.2.1 ∧ v.2.2.1 = List.range v.2.1 ∧ v.2.2.2.length = v.2.1 ∧
    orderCheck v.1 v.2.2.1 ∧ slotCheck v.1 v.2.2.1 v.2.2.2

private theorem testCheck : Checks check := by
  unfold check shape bound orderCheck cover slotCheck
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.or
    | apply Checks.edge
    | apply Reads.range
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | exact Reads.const _

/-! ### Correctness -/

private theorem overRange (n : ℕ) (P : ℕ → Prop) :
    (∀ a ∈ List.range n, P a) ↔ ∀ a : Fin n, P a.val := by
  simp only [List.mem_range, Fin.forall_iff]

private theorem order_iff (i : Instance) :
    orderCheck i (List.range i.1.2.2.2.1.length) ↔
      IsStrictOrder (Task i.1) (Prec i) ∧ IsChains i := by
  simp only [orderCheck, cover, overRange, Fin.val_inj]
  constructor
  · rintro ⟨irr, h⟩
    exact ⟨{ irrefl := irr, trans := fun a b c => (h a b c).1 }, fun a b c => (h a b c).2.1,
      fun a b c => (h a b c).2.2⟩
  · rintro ⟨ho, hs, hp⟩
    exact ⟨ho.irrefl, fun a b c => ⟨ho.trans a b c, hs a b c, hp a b c⟩⟩

private theorem shape_order_iff (i : Instance) :
    (shape i i.1.2.2.2.1.length ∧ orderCheck i (List.range i.1.2.2.2.1.length)) ↔
      WellFormed i := by
  rw [order_iff]
  constructor
  · rintro ⟨⟨-, hm, hr, hl, hb, rows, hd, pairs⟩, ho, hc⟩
    refine ⟨⟨⟨by omega, by omega, hl.trans hr.symm, ?_, ?_, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    · obtain ⟨b, he⟩ := List.length_eq_one_iff.mp hl
      simp [bound, he] at hb
      simp [he, hb]
    · intro r h
      obtain ⟨hs, hv⟩ := rows r h
      refine ⟨hs.trans hr.symm, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      change r.getD 0 0 ≤ bound i.1 0
      omega
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    refine ⟨⟨rfl, hm, hr, hl.trans hr, hb, ?_, hd, pairs⟩, ho, hc⟩
    intro r h
    obtain ⟨hs, hv⟩ := rows r h
    have h0 : r.getD 0 0 ≤ bound i.1 0 := hv 0 (by omega)
    exact ⟨hs.trans hr, by omega⟩

private theorem running_iff {i : Instance} (σ : Task i.1 → ℕ) (u : ℕ) (t : Task i.1) :
    t ∈ running i.1 σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem processors_iff (i : Instance) (σ : Task i.1 → ℕ) :
    (∀ u, (running i.1 σ u).card ≤ 2) ↔
      ∀ a b c, σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c := by
  simp only [← not_lt, Finset.two_lt_card_iff, running_iff (i := i)]
  constructor
  · intro h a b c hab hac
    by_contra! hn
    exact h (σ a) ⟨a, b, c, rfl, hab.symm, hac.symm, hn⟩
  · rintro h u ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    exact (h a b c (ha.trans hb.symm) (ha.trans hc.symm)).elim hab (fun e => e.elim hac hbc)

private theorem resource_iff {i : Instance} (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) ↔
      ∀ a b, σ a = σ b → req i.1 a 0 = 1 → req i.1 b 0 = 1 → a = b := by
  have hr := hw.2.2.1
  have hb := hw.2.2.2.1
  have hreq (t : Task i.1) : req i.1 t 0 ≤ 1 := by
    have hm : i.1.2.2.2.1.getD t [] ∈ i.1.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact List.getElem_mem _
    rw [← hb]
    exact (hw.1.1.2.2.2.2.1 _ hm).2 0 (by omega)
  have load (u : ℕ) : (∑ t ∈ running i.1 σ u, req i.1 t 0) =
      ((running i.1 σ u).filter fun t => req i.1 t 0 = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hreq t
    split <;> omega
  rw [hr]
  simp only [Nat.lt_one_iff, forall_eq, hb, load, Finset.card_le_one, Finset.mem_filter,
    running_iff (i := i)]
  exact ⟨fun h a b he ha hb => h (σ a) a ⟨rfl, ha⟩ b ⟨he.symm, hb⟩,
    fun h _ a ha b hb => h a b (ha.1.trans hb.1.symm) ha.2 hb.2⟩

private theorem slots_iff {i : Instance} (hw : WellFormed i) (times : List ℕ)
    (σ : Task i.1 → ℕ) (ht : ∀ a, times.getD a.val 0 = σ a) :
    slotCheck i (List.range i.1.2.2.2.1.length) times ↔
      (∀ a, σ a + 1 ≤ i.1.2.2.2.2) ∧ (∀ u, (running i.1 σ u).card ≤ i.1.1) ∧
      (∀ a b, Prec i a b → σ a + 1 ≤ σ b) ∧
      ∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k := by
  rw [hw.2.1, processors_iff i, resource_iff hw]
  simp only [slotCheck, overRange, ht, Fin.val_inj, Prec, req, Nat.succ_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩⟩

private def witness (i : Instance) (σ : Task i.1 → ℕ) : Cert :=
  (i.1.2.2.2.1.length, List.range i.1.2.2.2.1.length, List.ofFn σ)

private theorem complete {i : Instance} (hw : WellFormed i) (hf : PrecedenceFeasible i) :
    ∃ σ : Task i.1 → ℕ, (∀ a, σ a + 1 ≤ i.1.2.2.2.2) ∧ check (i, witness i σ) := by
  obtain ⟨σ, hs⟩ := hf
  obtain ⟨ha, ho⟩ := (shape_order_iff i).mpr hw
  refine ⟨σ, hs.1, ha, rfl, List.length_ofFn, ho, (slots_iff hw (List.ofFn σ) σ ?_).mpr hs⟩
  intro a
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem sound {i : Instance} {w : Cert} (h : check (i, w)) :
    WellFormed i ∧ PrecedenceFeasible i := by
  obtain ⟨n, ids, times⟩ := w
  change shape i n ∧ ids = List.range n ∧ times.length = n ∧ orderCheck i ids ∧
    slotCheck i ids times at h
  obtain ⟨ha, rfl, -, ho, hs⟩ := h
  have he := ha.1
  subst n
  have hw := (shape_order_iff i).mp ⟨ha, ho⟩
  exact ⟨hw, _, (slots_iff hw times (fun a => times.getD a.val 0) (fun _ => rfl)).mp hs⟩

/-! ### Certificate size and input decoding -/

private theorem witness_length {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i.1 → ℕ} (hd : ∀ a, σ a + 1 ≤ i.1.2.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 12 * (x.length + 1) ^ 2 := by
  -- The row count is bounded by frame count. The deadline itself need not be small,
  -- but normalising its payload costs at most one extra bit.
  let n := i.1.2.2.2.1.length
  have hsize : n ≤ x.length ∧ i.1.2.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨_, _, rfl, h, _⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
    obtain ⟨_, d, rfl, hrows, hd'⟩ := decoded_pair_parts h
    have he : decodeNat d = i.1.2.2.2.2 := Option.some.inj hd'
    have hs : i.1.2.2.2.2.size ≤ d.length + 1 := by
      rw [← he, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    have hn : n ≤ _ := decoded_list_length_le hrows
    simp only [List.length_append, length_delimit]
    omega
  have hr := bounded_nat_list_encode_length_le (List.range n) x.length
    (by simpa using hsize.1) (fun _ h => (List.mem_range.mp h).trans_le hsize.1)
  have ht := list_nat_encode_length_le (List.ofFn σ) (x.length + 1) (by
    intro t h
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    exact (Nat.size_le_size (Nat.le_of_succ_le (hd a))).trans hsize.2)
  have hn' := (size_le_self n).trans hsize.1
  have ht' := ht.trans (Nat.mul_le_mul_right _ (List.length_ofFn.le.trans hsize.1))
  simp only [witness, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith only [hr, ht', hn', Nat.zero_le x.length]

-- The certificate tests also exercise this specification on raw bit strings.
open Classical in
private noncomputable def verify (q : List Bool × List Bool) : Bool :=
  decide (∃ (i : Instance) (w : Cert),
    bitDecode q.1 = some i ∧ bitDecode q.2 = some w ∧ check (i, w))

/-- **RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem resourceConstrainedSchedulingChainsUnitResource_mem_NP :
    resourceConstrainedSchedulingChainsUnitResourceDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list hl) hn))))
      (polyDecodable_list (polyDecodable_prod hn hn))
  have hw : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod hl hl)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ PrecedenceFeasible i)
    (check := fun i w => check (i, w)) hi hw (Polynomial.C 12 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) testCheck (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [resourceConstrainedSchedulingChainsUnitResourceDec, hx]
  · obtain ⟨σ, hd, hc⟩ := complete hg.1 hg.2
    exact ⟨witness i σ, hc, by simpa using witness_length hx hd⟩

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource
