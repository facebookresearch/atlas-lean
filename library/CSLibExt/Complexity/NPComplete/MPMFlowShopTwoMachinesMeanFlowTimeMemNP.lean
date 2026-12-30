/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Two-machine MPM flow shop with total completion time in NP

The certificate gives a table of start times, machine assignments and finish times, and a
prefix sum of the last-stage finish times. It also supplies indices for scanning the table.
Closure under successor up to each list length guarantees coverage; the verifier never loops
up to an unchecked binary value. Sums are computed on decoded lists of summands.
A missing table entry has a fixed default and is subject to the same checks as an explicit
entry. Thus an accepted table always describes a total schedule, even if it is ragged.

The shared decoded-input tests verify the schedule without assuming canonical encodings.
The outer verifier checks decodability separately, before using the specification of `testsCheck`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

open BitstringEncoding Computability ComplexityTheory
open MPMFlowShopThreeMachines (MPMFlowShopInstance IsMPMFlowShopSchedule machineSet)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open DecodedInputTests (Checks mem_NP_of_checks)

/-! ### Reading fields and checking predicates on arbitrary successful decodings -/

-- Keep the explicit decoding arguments of the public interface used by temporal constraints.
-- Its two predicates are definitionally equal to the shared ones.
section

variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]

@[expose] public def Reads (f : X → A) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

@[expose] public def Tests (P : X → Prop) : Prop :=
  ∃ r : List Bool → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ P x)

public theorem Reads.input : Reads (fun x : X => x) :=
  DecodedInputTests.Reads.self

public theorem Reads.const (a : A) : Reads (fun _ : X => a) :=
  DecodedInputTests.Reads.const a

public theorem Reads.fst {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).1) :=
  DecodedInputTests.Reads.fst h

public theorem Reads.snd {f : X → A × B} (h : Reads f) : Reads (fun x => (f x).2) :=
  DecodedInputTests.Reads.snd h

public theorem Reads.lift {f : X → A} (h : Reads f) : Reads (fun y : X × B => f y.1) :=
  DecodedInputTests.Reads.lift h

public theorem unpackNat {f : X → ℕ} (h : Reads f) :
    ∃ r : List Bool → List Bool, IsPolyTime r ∧
      ∀ s x, bitDecode s = some x → decodeNat (r s) = f x := by
  obtain ⟨r, hp, hd⟩ := h
  exact ⟨r, hp, fun s x h => Option.some.inj (hd s x h)⟩

variable {a b : X → ℕ} {xs : X → List A} {P Q : X → Prop}

public theorem Reads.eq (ha : Reads a) (hb : Reads b) : Tests (fun x => a x = b x) :=
  Checks.eq ha hb

public theorem Reads.lt (ha : Reads a) (hb : Reads b) : Tests (fun x => a x < b x) :=
  Checks.lt ha hb

public theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x ∧ Q x) :=
  Checks.and hp hq

public theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun x => P x → Q x) :=
  Checks.imp hp hq

public theorem Reads.le (ha : Reads a) (hb : Reads b) : Tests (fun x => a x ≤ b x) :=
  Decoded.Reads.le ha hb

public theorem decodePack {s t : List Bool} {x : X} {a : A}
    (hx : bitDecode s = some x) (ha : bitDecode t = some a) :
    bitDecode (delimit s ++ t) = some (x, a) := by
  simp [GraphColoring.Verification.Top.decode_delimit_append, hx, ha]

public theorem Tests.all {R : X → A → Prop} (hl : Reads xs)
    (hr : Tests fun y : X × A => R y.1 y.2) : Tests (fun x => ∀ a ∈ xs x, R x a) :=
  Checks.all hl hr

public theorem Tests.ex {R : X → A → Prop} (hl : Reads xs)
    (hr : Tests fun y : X × A => R y.1 y.2) : Tests (fun x => ∃ a ∈ xs x, R x a) :=
  Checks.any hl hr

end

/-! ### The certificate and the local checks -/

private abbrev Inst := MPMFlowShopInstance
private abbrev Cell := ℕ × ℕ × ℕ
private abbrev Table := List (List Cell)
private abbrev Cert := List ℕ × Table × List ℕ

private def cell (t : Table) (p j : ℕ) : Cell := (t.getD p []).getD j (0, 0, 0)

private def covers (r : List ℕ) (l : List (List ℕ)) : Prop :=
  0 ∈ r ∧ ∀ j ∈ r, j < l.length → ∃ k ∈ r, j + 1 = k

private theorem covers.mem {r : List ℕ} {l : List (List ℕ)} (h : covers r l) {j : ℕ}
    (hj : j ≤ l.length) : j ∈ r := by
  induction j with
  | zero => exact h.1
  | succ j ih =>
    obtain ⟨_, hk, rfl⟩ := h.2 j (ih (by omega)) hj
    exact hk

private def distinctSets (r : List ℕ) (l : List (List ℕ)) : Prop :=
  ∀ p ∈ r, p < l.length → ∀ q ∈ r, q < l.length →
    (l.getD p []).toFinset = (l.getD q []).toFinset → p = q

private theorem distinct_iff {r : List ℕ} {l : List (List ℕ)} (h : covers r l) :
    distinctSets r l ↔ (l.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hd p q he
    have hp : p.val < l.length := by simpa using p.isLt
    have hq : q.val < l.length := by simpa using q.isLt
    apply Fin.ext
    apply hd _ (h.mem hp.le) hp _ (h.mem hq.le) hq
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
    simpa only [List.getElem_map] using he
  · intro hd p _ hp q _ hq he
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at he
    exact congrArg Fin.val (@hd ⟨p, by simpa⟩ ⟨q, by simpa⟩ (by
      simpa only [List.getElem_map] using he))

private def valid (i : Inst) (r : List ℕ) : Prop :=
  FlowShopScheduling.WellFormed i.1 ∧ i.2.length = i.1.1 ∧
    (∀ μ ∈ i.2, μ ≠ [] ∧ ∀ m ∈ μ, m < 2) ∧ distinctSets r i.2

private theorem valid_iff {i : Inst} {r : List ℕ} (h : covers r i.2) :
    valid i r ↔ WellFormed i := by
  unfold valid
  rw [distinct_iff h]
  rfl

-- The first two fields of each cell are start and finish; the last is the machine.
private def compatible (p j q k : ℕ) (u v : Cell) : Prop :=
  (p = q ∧ j = k) ∨ u.2.2 ≠ v.2.2 ∨
    (u.1 ≠ v.1 ∧ (u.2.1 ≤ v.1 ∨ v.2.1 ≤ u.1))

private def localCheck (i : Inst) (c : Cert) (p j : ℕ) : Prop :=
  let u := cell c.2.1 p j
  u.2.2 ∈ i.2.getD p [] ∧
  u.1 + (i.1.2.1.getD j []).getD p 0 = u.2.1 ∧
  (∀ q ∈ c.1, q < i.1.1 → p + 1 = q → u.2.1 ≤ (cell c.2.1 q j).1) ∧
  (p + 1 = i.1.1 → ∀ k ∈ c.1, j + 1 = k → c.2.2.getD j 0 + u.2.1 = c.2.2.getD k 0) ∧
  ∀ q ∈ c.1, q < i.1.1 → ∀ k ∈ c.1, k < i.1.2.1.length →
    compatible p j q k u (cell c.2.1 q k)

private def check (i : Inst) (c : Cert) : Prop :=
  covers c.1 i.2 ∧ covers c.1 i.1.2.1 ∧ valid i c.1 ∧ c.2.2.getD 0 0 = 0 ∧
  (∀ n ∈ c.1, i.1.2.1.length = n → c.2.2.getD n 0 ≤ i.1.2.2) ∧
  ∀ p ∈ c.1, p < i.1.1 → ∀ j ∈ c.1, j < i.1.2.1.length → localCheck i c p j

/-! ### Polynomial time for the local checks -/

private theorem testsSet {X : Type} [enc : BitstringEncoding X] {a b : X → List ℕ}
    (ha : DecodedInputTests.Reads a) (hb : DecodedInputTests.Reads b) :
    Checks (fun x => (a x).toFinset = (b x).toFinset) := by
  simp only [Finset.ext_iff, List.mem_toFinset, iff_iff_implies_and_implies, forall_and]
  exact (Checks.all ha (Checks.mem DecodedInputTests.Reads.self.snd hb.lift)).and
    (Checks.all hb (Checks.mem DecodedInputTests.Reads.self.snd ha.lift))

private theorem testsCheck : Checks (fun x : Inst × Cert => check x.1 x.2) := by
  simp only [check, covers, valid, FlowShopScheduling.WellFormed, distinctSets, localCheck,
    compatible, cell, ← List.length_pos_iff]
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.mem
    | apply Checks.lengthEq
    | apply Decoded.Reads.ltLen
    | apply Checks.lt
    | apply Decoded.Reads.le
    | apply Checks.eq
    | apply testsSet
    | exact DecodedInputTests.Reads.self
    | apply DecodedInputTests.Reads.fst
    | apply DecodedInputTests.Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.add
    | apply DecodedInputTests.Reads.const

/-! ### Soundness -/

private abbrev Stage (i : Inst) := Fin i.1.1
private abbrev Job (i : Inst) := Fin i.1.2.1.length
private abbrev Schedule (i : Inst) := Stage i → Job i → ℕ

private def cost (t : Table) (p n : ℕ) := ∑ j ∈ Finset.range n, (cell t p j).2.1

private theorem sound {i : Inst} {c : Cert} (h : check i c) :
    WellFormed i ∧ MPMFlowShopTwoMachinesMeanFlowTimeFeasible i := by
  obtain ⟨hr, hj, hv, hz, hb, ho⟩ := h
  have hw := (valid_iff hr).mp hv
  have hm (p : Stage i) : p.val ∈ c.1 := hr.mem (by rw [hw.2.1]; exact p.isLt.le)
  have hl (p : Stage i) (j : Job i) := ho _ (hm p) p.isLt _ (hj.mem j.isLt.le) j.isLt
  let σ : Schedule i := fun p j => (cell c.2.1 p j).1
  let a : Schedule i := fun p j => (cell c.2.1 p j).2.2
  have he (p : Stage i) (j : Job i) :
      σ p j + FlowShopScheduling.len i.1 p j = (cell c.2.1 p j).2.1 := (hl p j).2.1
  have sep (p : Stage i) (j : Job i) (q : Stage i) (k : Job i)
      (hne : (p, j) ≠ (q, k)) (ha : a p j = a q k) :
      σ p j ≠ σ q k ∧ (σ p j + FlowShopScheduling.len i.1 p j ≤ σ q k ∨
        σ q k + FlowShopScheduling.len i.1 q k ≤ σ p j) := by
    rw [he, he]
    rcases (hl p j).2.2.2.2 _ (hm q) q.isLt _ (hj.mem k.isLt.le) k.isLt with e | e | e
    · exact (hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))).elim
    · exact (e ha).elim
    · exact e
  refine ⟨hw, σ, a, ⟨fun p j => (hl p j).1, fun p j q k hne ha => (sep p j q k hne ha).2,
    ?_⟩, fun p j q k hne ha => (sep p j q k hne ha).1, ?_⟩
  · intro p hp j
    rw [he]
    exact (hl p j).2.2.1 _ (hm ⟨_, hp⟩) hp rfl
  · intro p hp
    have hs (n : ℕ) (hn : n ≤ i.1.2.1.length) : cost c.2.1 p n = c.2.2.getD n 0 := by
      induction n with
      | zero => simpa [cost] using hz.symm
      | succ n ih =>
        rw [cost, Finset.sum_range_succ, ← cost, ih (by omega)]
        exact (hl p ⟨n, hn⟩).2.2.2.1 hp _ (hj.mem hn) rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => (cell c.2.1 p j).2.1), ← cost, hs _ le_rfl]
    exact hb _ (hj.mem le_rfl) rfl

/-! ### Building a certificate -/

private def scheduleTable {i : Inst} (σ a : Schedule i) : Table :=
  List.ofFn fun p => List.ofFn fun j => (σ p j, σ p j + FlowShopScheduling.len i.1 p j, a p j)

private theorem cell_table {i : Inst} (σ a : Schedule i) (p : Stage i) (j : Job i) :
    cell (scheduleTable σ a) p j = (σ p j, σ p j + FlowShopScheduling.len i.1 p j, a p j) := by
  simp [cell, scheduleTable, p.isLt, j.isLt]

private def certificate {i : Inst} (σ a : Schedule i) : Cert :=
  let t := scheduleTable σ a
  (List.range (max i.1.1 i.1.2.1.length + 1), t,
    List.ofFn fun n : Fin (i.1.2.1.length + 1) => cost t (i.1.1 - 1) n)

private theorem prefix_eq {i : Inst} (σ a : Schedule i) {n : ℕ} (hn : n ≤ i.1.2.1.length) :
    (certificate σ a).2.2.getD n 0 = cost (scheduleTable σ a) (i.1.1 - 1) n := by
  simp only [certificate, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (Nat.lt_succ_of_le hn), Option.getD_some]

private theorem cost_last {i : Inst} (σ a : Schedule i) (p : Stage i) (hp : p.val + 1 = i.1.1) :
    cost (scheduleTable σ a) (i.1.1 - 1) i.1.2.1.length =
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) := by
  rw [show i.1.1 - 1 = p.val by omega, cost, ← Fin.sum_univ_eq_sum_range]
  simp only [cell_table]

private theorem complete {i : Inst} {σ a : Schedule i} (hw : WellFormed i)
    (ha : IsMPMFlowShopSchedule i σ a)
    (hd : ∀ p j q k, (p, j) ≠ (q, k) → a p j = a q k → σ p j ≠ σ q k)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) :
    check i (certificate σ a) := by
  have hc (l : List (List ℕ)) (h : l.length ≤ max i.1.1 i.1.2.1.length) :
      covers (certificate σ a).1 l := by
    refine ⟨List.mem_range.mpr (by omega), fun j _ hj => ⟨j + 1, List.mem_range.mpr ?_, rfl⟩⟩
    omega
  have hr := hc i.2 (by rw [hw.2.1]; exact le_max_left _ _)
  refine ⟨hr, hc _ (le_max_right _ _), (valid_iff hr).mpr hw, ?_, ?_, ?_⟩
  · rw [prefix_eq σ a (Nat.zero_le _)]
    simp [cost]
  · rintro n _ rfl
    have hpos := hw.1.1
    let p : Stage i := ⟨i.1.1 - 1, by omega⟩
    have hp : p.val + 1 = i.1.1 := by dsimp [p]; omega
    rw [prefix_eq σ a le_rfl, cost_last σ a p hp]
    exact hb p hp
  · intro p _ hp j _ hj
    let P : Stage i := ⟨p, hp⟩
    let J : Job i := ⟨j, hj⟩
    dsimp only [localCheck]
    have entry (q k : ℕ) (hq : q < i.1.1) (hk : k < i.1.2.1.length) :
        cell (certificate σ a).2.1 q k = (σ ⟨q, hq⟩ ⟨k, hk⟩,
          σ ⟨q, hq⟩ ⟨k, hk⟩ + FlowShopScheduling.len i.1 ⟨q, hq⟩ ⟨k, hk⟩, a ⟨q, hq⟩ ⟨k, hk⟩) :=
      cell_table σ a ⟨q, hq⟩ ⟨k, hk⟩
    rw [entry p j hp hj]
    refine ⟨ha.1 P J, rfl, ?_, ?_, ?_⟩
    · rintro q _ hq rfl
      rw [entry _ _ hq hj]
      exact ha.2.2 P hq J
    · rintro hlast k _ rfl
      rw [prefix_eq σ a hj.le, prefix_eq σ a hj, cost, cost, Finset.sum_range_succ,
        show i.1.1 - 1 = p by omega]
      exact congrArg (fun u : Cell => (∑ k ∈ Finset.range j, (cell (scheduleTable σ a) p k).2.1) +
        u.2.1) (entry p j hp hj).symm
    · intro q _ hq k _ hk
      rw [entry q k hq hk]
      let Q : Stage i := ⟨q, hq⟩
      let K : Job i := ⟨k, hk⟩
      by_cases e : (P, J) = (Q, K)
      · exact Or.inl ⟨congrArg (fun z => z.1.val) e, congrArg (fun z => z.2.val) e⟩
      by_cases m : a P J = a Q K
      · exact Or.inr (Or.inr ⟨hd P J Q K e m, ha.2.1 P J Q K e m⟩)
      · exact Or.inr (Or.inl m)

/-! ### Certificate length -/

private theorem inputBounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) : i.1.1 ≤ x.length ∧ i.1.2.1.length ≤ x.length ∧
      i.1.2.2.size ≤ x.length + 1 := by
  have hr := decoded_snd_list_length_le hx
  rw [hw.2.1] at hr
  obtain ⟨s, _, rfl, hs, _⟩ := decoded_pair_parts hx
  have hj := decoded_middle_list_length_le hs
  obtain ⟨_, v, rfl, _, hv⟩ := decoded_pair_parts hs
  obtain ⟨_, b, rfl, _, hb⟩ := decoded_pair_parts hv
  have e : decodeNat b = i.1.2.2 := Option.some.inj hb
  have he := length_normalizeNat_le b
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, e] at he
  refine ⟨hr, hj.trans ?_, he.trans ?_⟩ <;> simp only [List.length_append, length_delimit] <;> omega

private theorem finishBound {i : Inst} {σ a : Schedule i} (ha : IsMPMFlowShopSchedule i σ a)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) (p : Stage i) (j : Job i) :
    σ p j + FlowShopScheduling.len i.1 p j ≤ i.1.2.2 := by
  have hp := p.isLt
  have h (m : ℕ) (hm : m ≤ i.1.1 - 1) :
      σ ⟨m, by omega⟩ j + FlowShopScheduling.len i.1 ⟨m, by omega⟩ j ≤ i.1.2.2 := by
    induction hm using Nat.decreasingInduction with
    | self =>
      let q : Stage i := ⟨i.1.1 - 1, by omega⟩
      refine le_trans ?_ (hb q (by dsimp [q]; omega))
      exact Finset.single_le_sum (f := fun k => σ q k + FlowShopScheduling.len i.1 q k)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    | of_succ k hk ih =>
      exact (ha.2.2 ⟨k, by omega⟩ (by simp; omega) j).trans ((Nat.le_add_right _ _).trans ih)
  exact h p (by omega)

private theorem certBound {x : List Bool} {i : Inst} {σ a : Schedule i}
    (hx : bitDecode x = some i) (hw : WellFormed i) (ha : IsMPMFlowShopSchedule i σ a)
    (hb : ∀ p : Stage i, p.val + 1 = i.1.1 →
      ∑ j, (σ p j + FlowShopScheduling.len i.1 p j) ≤ i.1.2.2) :
    (bitEncode (certificate σ a)).length ≤ 73 * (x.length + 1) ^ 3 := by
  obtain ⟨hr, hj, hk⟩ := inputBounds hx hw
  -- With y = |x| + 1 each scalar needs at most y bits. Each list frame doubles its
  -- payload and adds one bit, so a cell costs at most 5y + 2 bits before framing.
  let y := x.length + 1
  have hy : 1 ≤ y := by omega
  have hR := bounded_nat_list_encode_length_le (List.range (max i.1.1 i.1.2.1.length + 1)) y
    (by rw [List.length_range]; omega) (fun j hj => (List.mem_range.mp hj).trans_le (by omega))
  have hT : (bitEncode (scheduleTable σ a)).length ≤ y * (2 * (y * (2 * (5 * y + 2) + 1)) + 1) := by
    unfold scheduleTable
    refine Decoded.list_bound (by rw [List.length_ofFn]; omega) (List.forall_mem_ofFn_iff.mpr ?_)
    intro p
    refine Decoded.list_bound (by rw [List.length_ofFn]; omega) (List.forall_mem_ofFn_iff.mpr ?_)
    intro j
    have he := finishBound ha hb p j
    have hf := (Nat.size_le_size he).trans hk
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans he)).trans hk
    have hp : p.val < i.2.length := by rw [hw.2.1]; exact p.isLt
    have hm := ha.1 p j
    rw [machineSet, List.getD_eq_getElem _ _ hp] at hm
    have hm' := (hw.2.2.1 _ (List.getElem_mem hp)).2 _ hm
    have hma := size_le_self (a p j)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hS : (bitEncode (certificate σ a).2.2).length ≤ y * (2 * y + 1) := by
    have hpos := hw.1.1
    let p : Stage i := ⟨i.1.1 - 1, by omega⟩
    have hp : p.val + 1 = i.1.1 := by dsimp [p]; omega
    unfold certificate
    refine Decoded.list_bound (by rw [List.length_ofFn]; omega) (List.forall_mem_ofFn_iff.mpr ?_)
    intro n
    rw [BinaryNatEncoding.length_bitEncode]
    apply le_trans _ hk
    apply Nat.size_le_size
    refine le_trans ?_ ((cost_last σ a p hp).trans_le (hb p hp))
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_of_lt_succ n.isLt))
  refine (Decoded.pair_bound hR (Decoded.pair_bound hT hS)).trans ?_
  unfold Decoded.pairSize
  have h₂ : y ≤ y * y := Nat.le_mul_of_pos_right _ hy
  have h₃ : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy
  change _ ≤ 73 * y ^ 3
  nlinarith only [hy, h₂, h₃]

/-- **MULTI-PURPOSE MACHINE FLOW SHOP WITH TWO MACHINES TO MINIMIZE TOTAL COMPLETION TIME
(`FMPM2||∑ Cᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem mpmFlowShopTwoMachinesMeanFlowTime_mem_NP :
    mpmFlowShopTwoMachinesMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have pn := polyDecodable_nat
  have pl := polyDecodable_list pn
  have pm := polyDecodable_list pl
  have pi : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod pn (polyDecodable_prod pm pn)) pm
  have pt := polyDecodable_list (polyDecodable_list
    (polyDecodable_prod pn (polyDecodable_prod pn pn)))
  have pc : PolyDecodable Cert := polyDecodable_prod pl (polyDecodable_prod pt pl)
  refine mem_NP_of_checks (good := fun i =>
    WellFormed i ∧ MPMFlowShopTwoMachinesMeanFlowTimeFeasible i)
    pi pc (Polynomial.C 73 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testsCheck (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [mpmFlowShopTwoMachinesMeanFlowTimeDec, hx]
  · obtain ⟨hw, σ, a, ha, hd, hb⟩ := h
    exact ⟨certificate σ a, complete hw ha hd hb, by simpa using certBound hx hw ha hb⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
