/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Tactic.Linarith

/-!
# NP membership for unit-time multipurpose open shops with release dates and late jobs

A certificate lists indices covering the jobs and stages, and for each job gives a ticket and
one (start time, machine) pair per stage. Jobs using a ticket below the budget must have distinct
tickets; all others must meet their due dates. Unit durations turn non-overlap into inequality
of start times. To bound their sizes we compress the starts above the largest release date by
rank, never delaying an operation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)

private abbrev Inst := MultipurposeUnitOpenShopReleaseLateJobsInstance
private abbrev Row := ℕ × List (ℕ × ℕ)
private abbrev Cert := List ℕ × List Row
private abbrev Bits := List Bool

/-! ### The certificate predicate -/

private def Covers (L : List ℕ) (n : ℕ) : Prop :=
  0 ∈ L ∧ ∀ k ∈ L, k < n → ∃ t ∈ L, k + 1 = t

private def Each (L : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ k ∈ L, k < n → P k

private theorem each_iff {L : List ℕ} {n : ℕ} (h : Covers L n) (P : ℕ → Prop) :
    Each L n P ↔ ∀ k : Fin n, P k := by
  have hm (k : ℕ) (hk : k ≤ n) : k ∈ L := by
    induction k with
    | zero => exact h.1
    | succ k ih =>
      obtain ⟨t, ht, rfl⟩ := h.2 k (ih (by omega)) hk
      exact ht
  exact ⟨fun p k => p k (hm k k.isLt.le) k.isLt, fun p k _ hk => p ⟨k, hk⟩⟩

private def ticket (c : Cert) (j : ℕ) : ℕ := (c.2.getD j (0, [])).1

private def op (c : Cert) (j s : ℕ) : ℕ × ℕ := ((c.2.getD j (0, [])).2.getD s (0, 0))

private def shape (i : Inst) (c : Cert) : Prop :=
  (0 < i.1.2.1.length ∧ (∀ M ∈ i.1.2.1, ∀ k ∈ M, k < i.1.1) ∧
    Each c.1 i.1.2.1.length fun s => Each c.1 i.1.2.1.length fun t =>
      (i.1.2.1.getD s []).toFinset = (i.1.2.1.getD t []).toFinset → s = t) ∧
  (∀ M ∈ i.1.2.1, 0 < M.length) ∧
  (∀ job ∈ i.1.2.2.1, job.length = i.1.2.1.length) ∧
  (∀ job ∈ i.1.2.2.1, ∀ p ∈ job, p = 1) ∧ i.2.length = i.1.2.2.1.length

-- Default entries outside the certificate are allowed: the read-out still defines a total
-- schedule, and every entry it uses is checked, including any defaulted ones.
private def slots (i : Inst) (c : Cert) : Prop :=
  Each c.1 i.1.2.2.1.length fun j => Each c.1 i.1.2.1.length fun s =>
    (op c j s).2 ∈ i.1.2.1.getD s [] ∧
    (¬ (op c j s).1 < (i.2.getD j (0, 0)).1) ∧
    ((¬ ticket c j < i.1.2.2.2) → (op c j s).1 < (i.2.getD j (0, 0)).2) ∧
    (Each c.1 i.1.2.1.length fun t => (op c j s).1 = (op c j t).1 → s = t) ∧
    Each c.1 i.1.2.2.1.length fun k => Each c.1 i.1.2.1.length fun t =>
      (op c j s).2 = (op c k t).2 → (op c j s).1 = (op c k t).1 → j = k

private def check (i : Inst) (c : Cert) : Prop :=
  Covers c.1 i.1.2.1.length ∧ Covers c.1 i.1.2.2.1.length ∧ shape i c ∧ slots i c ∧
    Each c.1 i.1.2.2.1.length fun j => Each c.1 i.1.2.2.1.length fun k =>
      ticket c j < i.1.2.2.2 → ticket c j = ticket c k → j = k

private theorem testsCheck : Checks (fun z : Inst × Cert => check z.1 z.2) := by
  simp only [check, Covers, shape, slots, Each, ticket, op, le_antisymm_iff (α := Finset ℕ),
    Finset.subset_iff, List.mem_toFinset]
  repeat' first
    | apply Checks.and
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.all
    | apply Checks.any
    | apply Checks.mem
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Decoded.Readable.get
    | apply Decoded.Readable.len
    | apply Decoded.Readable.add
    | apply Reads.fst
    | apply Reads.snd
    | exact Reads.const _

/-! ### Soundness -/

private theorem distinct_iff (μ : List (List ℕ)) :
    (∀ s t : Fin μ.length, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s.val = t.val) ↔
      (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h s t he
    have hs : s.val < μ.length := by simpa using s.isLt
    have ht : t.val < μ.length := by simpa using t.isLt
    apply Fin.ext
    apply h ⟨s, hs⟩ ⟨t, ht⟩
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ hs,
      List.getD_eq_getElem _ _ ht] using he
  · intro h s t he
    have e := @h ⟨s, by simp⟩ ⟨t, by simp⟩
    apply congrArg Fin.val (e _)
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ s.isLt,
      List.getD_eq_getElem _ _ t.isLt] using he

private theorem shape_iff {i : Inst} {c : Cert} (hs : Covers c.1 i.1.2.1.length) :
    shape i c ↔ WellFormed i := by
  simp only [shape, each_iff hs, distinct_iff, WellFormed, MultipurposeOpenShopMakespan.WellFormed,
    StagesWellFormed, List.length_pos_iff, and_assoc]

private theorem unitTime {i : Inst} (h : WellFormed i) (j : Job i.1) (s : Stage i.1) :
    processingTime i.1 j s = 1 := by
  have hm := List.get_mem i.1.2.2.1 j
  have hl : s.val < (i.1.2.2.1.get j).length := by rw [h.1.2.2 _ hm]; exact s.isLt
  rw [processingTime, List.getD_eq_getElem _ _ hl]
  exact h.2.1 _ hm _ (List.getElem_mem hl)

private theorem sound {i : Inst} {c : Cert} (h : check i c) :
    WellFormed i ∧ MultipurposeUnitOpenShopReleaseLateJobsFeasible i := by
  obtain ⟨hs, hj, hw, ht, hq⟩ := h
  have wf := (shape_iff (i := i) (c := c) hs).mp hw
  simp only [slots, each_iff hs, each_iff hj] at ht hq
  have hm (j : Job i.1) (s : Stage i.1) : (op c j s).2 ∈ i.1.2.1.get s := by
    simpa only [List.getD_eq_getElem _ _ s.isLt, List.get_eq_getElem] using (ht j s).1
  let σ := fun (j : Job i.1) (s : Stage i.1) => (op c j s).1
  let a := fun (j : Job i.1) (s : Stage i.1) =>
    (⟨(op c j s).2, wf.1.1.2.1 _ (List.get_mem _ s) _ (hm j s)⟩ : Fin i.1.1)
  refine ⟨wf, σ, a, ⟨hm, ?_, ?_⟩, fun j s => le_of_not_gt (ht j s).2.1, ?_⟩
  · intro j s t hst
    rw [unitTime wf, unitTime wf, Nat.Ico_succ_singleton, Nat.Ico_succ_singleton,
      Finset.disjoint_singleton]
    exact fun e => hst (Fin.ext ((ht j s).2.2.2.1 t e))
  · intro j s k t hne ha
    rw [unitTime wf, unitTime wf, Nat.Ico_succ_singleton, Nat.Ico_succ_singleton,
      Finset.disjoint_singleton]
    intro e
    have hjk : j = k := Fin.ext ((ht j s).2.2.2.2 k t (congrArg Fin.val ha) e)
    subst k
    exact hne (Prod.ext rfl (Fin.ext ((ht j s).2.2.2.1 t e)))
  · have late (j : Job i.1) (hl : (i.2.getD j (0, 0)).2 < completionTime (processingTime i.1) σ j) :
        ticket c j < i.1.2.2.2 := by
      by_contra hn
      apply hl.not_ge
      apply Finset.sup_le_iff.mpr
      intro s _
      rw [unitTime wf]
      exact (ht j s).2.2.1 hn
    apply le_trans _ (Finset.card_range i.1.2.2.2).le
    apply Finset.card_le_card_of_injOn (fun j : Job i.1 => ticket c j)
    · exact fun j hmem => Finset.mem_range.mpr (late j (Finset.mem_filter.mp hmem).2)
    · exact fun j hmem k _ e => Fin.ext (hq j k (late j (Finset.mem_filter.mp hmem).2) e)

/-! ### Short witnesses -/

-- Replace a start by the smaller of itself and the largest release plus the number of
-- strictly earlier operations. The latter is strictly increasing on attained starts.
private def shrink {α : Type} [Fintype α] (R : ℕ) (f : α → ℕ) (a : α) : ℕ :=
  min (f a) (R + (Finset.univ.filter fun b => f b < f a).card)

private theorem shrink_eq {α : Type} [Fintype α] {R : ℕ} {f : α → ℕ} {a b : α}
    (he : shrink R f a = shrink R f b) : f a = f b := by
  have inc {u v : α} (hl : f u < f v) : shrink R f u < shrink R f v := by
    apply min_lt_min hl
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hx).2 hl⟩, fun h => ?_⟩
    have hu := h (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hl⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp hu).2
  exact le_antisymm (le_of_not_gt fun h => (inc h).ne he.symm) (le_of_not_gt fun h => (inc h).ne he)

-- Give every late job a different number below K; K itself denotes no ticket.
private theorem tickets {α : Type} (S : Finset α) {K : ℕ} (hb : S.card ≤ K) :
    ∃ q : α → ℕ, (∀ a, q a ≤ K) ∧ (∀ a ∈ S, q a < K) ∧
      ∀ a b, q a < K → q a = q b → a = b := by
  classical
  let e := Fintype.equivFin S
  let q (a : α) := if h : a ∈ S then (e ⟨a, h⟩).val else K
  have hm (a : α) (h : a ∈ S) : q a < K := by
    rw [show q a = _ from dite_eq_left h]
    exact lt_of_lt_of_le (e ⟨a, h⟩).isLt ((Fintype.card_coe S).le.trans hb)
  refine ⟨q, fun a => ?_, hm, fun a b ha he => ?_⟩
  · by_cases h : a ∈ S
    · exact (hm a h).le
    · simp [q, h]
  · have h (x : α) (hx : q x < K) : x ∈ S := by
      by_contra hn
      simp [q, hn] at hx
    have hb' := h b (he ▸ ha)
    simp only [q, dite_eq_left (h a ha), dite_eq_left hb'] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))

private def certOf {n r : ℕ} (q : Fin n → ℕ) (b : Fin n → Fin r → ℕ × ℕ) : Cert :=
  (List.range (max n r + 1), List.ofFn fun j => (q j, List.ofFn (b j)))

private theorem rangeCovers {m n : ℕ} (h : n ≤ m) : Covers (List.range (m + 1)) n := by
  refine ⟨by simp, fun k _ hk => ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem readOfFn {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem certChecks {i : Inst} (wf : WellFormed i)
    (σ : Job i.1 → Stage i.1 → ℕ) (a : Job i.1 → Stage i.1 → Fin i.1.1)
    (ha : MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule i.1.1 i.1.2.1
      (processingTime i.1) σ a)
    (hr : ∀ (j : Job i.1) s, (i.2.getD j (0, 0)).1 ≤ σ j s)
    (R : ℕ) (hR : ∀ j : Job i.1, (i.2.getD j (0, 0)).1 ≤ R) (q : Job i.1 → ℕ)
    (hl : ∀ j : Job i.1, (i.2.getD j (0, 0)).2 < completionTime (processingTime i.1) σ j →
      q j < i.1.2.2.2)
    (hq : ∀ j k, q j < i.1.2.2.2 → q j = q k → j = k) :
    check i (certOf q fun j s => (shrink R (Function.uncurry σ) (j, s), (a j s).val)) := by
  let b := fun (j : Job i.1) (s : Stage i.1) => (shrink R (Function.uncurry σ) (j, s), (a j s).val)
  let c := certOf q b
  have hs : Covers c.1 i.1.2.1.length := rangeCovers (le_max_right _ _)
  have hj : Covers c.1 i.1.2.2.1.length := rangeCovers (le_max_left _ _)
  have ht (j : Job i.1) : ticket c j = q j := by simp only [ticket, c, certOf, readOfFn]
  have ho (j : Job i.1) (s : Stage i.1) : op c j s = b j s := by
    simp only [op, c, certOf, readOfFn]
  change check i c
  refine ⟨hs, hj, (shape_iff (c := c) hs).mpr wf, ?_, ?_⟩
  · simp only [slots, each_iff hs, each_iff hj, ho, ht, b]
    intro j s
    refine ⟨?_, not_lt.mpr (le_min (hr j s) ((hR j).trans (Nat.le_add_right _ _))), ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ s.isLt]
      exact ha.1 j s
    · intro hn
      have hd := le_of_not_gt (mt (hl j) hn)
      have h := Finset.sup_le_iff.mp hd s (Finset.mem_univ _)
      rw [unitTime wf] at h
      exact lt_of_le_of_lt (min_le_left _ _) (show σ j s < _ from h)
    · intro t e
      by_contra hn
      have hd := ha.2.1 j s t (fun he => hn (congrArg Fin.val he))
      rw [unitTime wf, unitTime wf, Nat.Ico_succ_singleton, Nat.Ico_succ_singleton,
        Finset.disjoint_singleton] at hd
      exact hd (shrink_eq (f := Function.uncurry σ) e)
    · intro k t he e
      by_contra hn
      have hd := ha.2.2 j s k t (fun h => hn (congrArg (fun p => p.1.val) h)) (Fin.ext he)
      rw [unitTime wf, unitTime wf, Nat.Ico_succ_singleton, Nat.Ico_succ_singleton,
        Finset.disjoint_singleton] at hd
      exact hd (shrink_eq (f := Function.uncurry σ) e)
  · simp only [each_iff hj, ht]
    exact fun j k h e => congrArg Fin.val (hq j k h e)

private theorem certBound {n r y : ℕ} (hn : n < y) (hr : r < y) (q : Fin n → ℕ)
    (b : Fin n → Fin r → ℕ × ℕ) (hq : ∀ j, (q j).size ≤ y)
    (hb : ∀ j s, (b j s).1.size ≤ y * y + 1 ∧ (b j s).2.size ≤ y) :
    (bitEncode (certOf q b)).length ≤ 40 * y ^ 4 := by
  have hlen : max n r + 1 ≤ y := by omega
  have hi := bounded_nat_list_encode_length_le (List.range (max n r + 1)) y (by simpa using hlen)
    (fun _ h => (List.mem_range.mp h).trans_le hlen)
  let D := 2 * (y * y + 1) + y + 1
  have ho (j : Fin n) : (bitEncode (List.ofFn (b j))).length ≤ y * (2 * D + 1) := by
    apply Decoded.list_bound (m := y) (a := D) (by simpa using hr.le)
    intro p hp
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hb j s
    unfold D
    omega
  let rows := List.ofFn fun j => (q j, List.ofFn (b j))
  let B := 2 * y + 1 + y * (2 * D + 1)
  have hl : (bitEncode rows).length ≤ y * (2 * B + 1) := by
    apply Decoded.list_bound (m := y) (a := B) (by simpa [rows] using hn.le)
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact Decoded.pair_bound (by simpa [BinaryNatEncoding.length_bitEncode] using hq j) (ho j)
  refine (Decoded.pair_bound hi hl).trans ?_
  unfold Decoded.pairSize B D
  have h1 : 1 ≤ y := by omega
  have h2 : y ≤ y * y := Nat.le_mul_of_pos_right _ h1
  have h3 : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ h1
  have h4 : y * y * y ≤ y * y * y * y := Nat.le_mul_of_pos_right _ h1
  nlinarith only [h1, h2, h3, h4]

-- Even a noncanonical binary field grows by at most one bit on re-encoding.
private theorem decodedSize {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    n.size ≤ p.length + 1 := by
  have he : decodeNat p = n := Option.some.inj h
  simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
    BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem parameters {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.2.2.1.length ≤ x.length ∧ i.1.2.1.length ≤ x.length ∧
    i.1.1.size ≤ x.length + 1 ∧ i.1.2.2.2.size ≤ x.length + 1 ∧
    (∀ d ∈ i.2, d.1.size ≤ x.length + 1) := by
  obtain ⟨⟨m, μ, jobs, K⟩, dates⟩ := i
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hx
  obtain ⟨p, w, rfl, hp, hw⟩ := decoded_pair_parts hu
  obtain ⟨s, z, rfl, hs, hz⟩ := decoded_pair_parts hw
  obtain ⟨t, k, rfl, ht, hk⟩ := decoded_pair_parts hz
  have hn := decoded_list_length_le ht
  have hr := decoded_list_length_le hs
  have hm := decodedSize hp
  have hb := decodedSize hk
  have hd := sum_le_of_decode (fun d : ℕ × ℕ => d.1.size - 1) (by
    rintro b ⟨r, d⟩ h
    obtain ⟨a, c, rfl, ha, _⟩ := decoded_pair_parts h
    have := decodedSize ha
    simp only [List.length_append, length_delimit]
    omega) hv
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, by omega, by omega, fun d h => ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun d : ℕ × ℕ => d.1.size - 1) h)
  omega

private theorem complete {i : Inst} {x : Bits} (hx : bitDecode x = some i) (wf : WellFormed i)
    (h : MultipurposeUnitOpenShopReleaseLateJobsFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 40 * (x.length + 1) ^ 4 ∧ check i c := by
  obtain ⟨σ, a, ha, hr, hb⟩ := h
  obtain ⟨q, hq, hl, hinj⟩ := tickets _ hb
  obtain ⟨hn, hs, hm, hk, hd⟩ := parameters hx
  let R := i.2.toFinset.sup Prod.fst
  have hR (j : Job i.1) : (i.2.getD j (0, 0)).1 ≤ R := by
    rw [List.getD_eq_getElem _ _ (by rw [wf.2.2]; exact j.isLt)]
    exact Finset.le_sup (f := Prod.fst) (List.mem_toFinset.mpr (List.getElem_mem _))
  have hc := certChecks wf σ a ha hr R hR q
    (fun j hj => hl j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) hinj
  refine ⟨_, ?_, hc⟩
  apply certBound (Nat.lt_succ_of_le hn) (Nat.lt_succ_of_le hs) _ _
    (fun j => (Nat.size_le_size (hq j)).trans hk)
  intro j s
  refine ⟨?_, (Nat.size_le_size (a j s).isLt.le).trans hm⟩
  let y := x.length + 1
  have hR' : R < 2 ^ (y * y) := by
    apply Nat.lt_of_le_of_lt _ (Nat.sub_lt (by positivity : 0 < 2 ^ (y * y)) (by decide : 0 < 1))
    apply Finset.sup_le_iff.mpr
    intro d hmem
    have hy : y ≤ y * y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact Nat.le_sub_one_of_lt (Nat.size_le.mp ((hd d (List.mem_toFinset.mp hmem)).trans hy))
  have hcard : Fintype.card (Job i.1 × Stage i.1) ≤ y * y := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.le_succ_of_le hn) (Nat.le_succ_of_le hs)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (min_le_right _ _)
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add hR' (lt_of_le_of_lt ((Finset.card_le_univ _).trans hcard)
    Nat.lt_two_pow_self)

/-- **`OMPM|p_ij=1;r_i|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeUnitOpenShopReleaseLateJobs_mem_NP :
    multipurposeUnitOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod hn hn)
  have rows := polyDecodable_list (polyDecodable_list hn)
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_prod hn
    (polyDecodable_prod rows (polyDecodable_prod rows hn))) pairs
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn pairs))
  refine mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ MultipurposeUnitOpenShopReleaseLateJobsFeasible i)
    hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 4) (fun x => ?_) testsCheck
    (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [multipurposeUnitOpenShopReleaseLateJobsDec, hx]
  · obtain ⟨c, hlen, hcheck⟩ := complete hx hg.1 hg.2
    exact ⟨c, hcheck, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUnitOpenShopReleaseLateJobs
