/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-!
# NP membership for the three-machine multi-purpose flow shop

The certificate gives stage-by-job tables of starts, finishes and machine choices. Missing
cells default to zero: the tests check the resulting values at every operation, so no table
shape assumption is needed for soundness. The verifier checks finish times by addition, then
uses only comparisons for deadlines, stage order and exclusion.
A fourth list supplies loop indices. It contains the stage and job counts and is closed under
taking predecessors of positive entries. Thus loops over the list, restricted to the relevant
bounds, visit every required index without ever iterating up to an unchecked binary number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests

private abbrev Table := List (List ℕ)
private abbrev Certificate := List ℕ × Table × Table × Table

private def cell (t : Table) (p j : ℕ) := (t.getD p []).getD j 0

private def indices (i : MPMFlowShopInstance) (l : List ℕ) : Prop :=
  i.1.1 ∈ l ∧ (∃ n ∈ l, i.1.2.1.length = n) ∧
    ∀ n ∈ l, 0 < n → ∃ m ∈ l, m + 1 = n

private def shape (i : MPMFlowShopInstance) (l : List ℕ) : Prop :=
  FlowShopScheduling.WellFormed i.1 ∧ i.2.length = i.1.1 ∧
    (∀ μ ∈ i.2, ¬μ.length = 0 ∧ ∀ m ∈ μ, m < 3) ∧
    ∀ p ∈ l, ∀ q ∈ l, p < i.2.length → q < i.2.length →
      (i.2.getD p []).toFinset = (i.2.getD q []).toFinset → p = q

private def operations (i : MPMFlowShopInstance) (c : Certificate) : Prop :=
  let start := cell c.2.1
  let finish := cell c.2.2.1
  let assign := cell c.2.2.2
  ∀ p ∈ c.1, ∀ j ∈ c.1, p < i.1.1 → j < i.1.2.1.length →
    assign p j ∈ i.2.getD p [] ∧
    start p j + cell i.1.2.1 j p = finish p j ∧ finish p j ≤ i.1.2.2 ∧
    ∀ q ∈ c.1, q < i.1.1 → (p + 1 = q → finish p j ≤ start q j) ∧
      ∀ k ∈ c.1, k < i.1.2.1.length → ¬(p = q ∧ j = k) → assign p j = assign q k →
        finish p j ≤ start q k ∨ finish q k ≤ start p j

private def accepts (z : MPMFlowShopInstance × Certificate) : Prop :=
  indices z.1 z.2.1 ∧ shape z.1 z.2.1 ∧ operations z.1 z.2

-- Each application consumes one logical connective, list loop, comparison or projection.
local macro "checkFields" : tactic => `(tactic|
  repeat' first
    | exact Reads.self
    | apply Reads.const
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD
    | apply Decoded.Reads.add
    | apply Checks.and
    | apply Checks.or
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Decoded.Reads.ltLen
    | apply Checks.mem
    | apply Checks.eq
    | apply Checks.lt
    | apply Decoded.Reads.le)

private theorem checksIndices : Checks fun z : MPMFlowShopInstance × Certificate =>
    indices z.1 z.2.1 := by
  unfold indices
  checkFields

private theorem checksShape : Checks fun z : MPMFlowShopInstance × Certificate =>
    shape z.1 z.2.1 := by
  unfold shape FlowShopScheduling.WellFormed
  simp only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  checkFields

private theorem checksOperations : Checks fun z : MPMFlowShopInstance × Certificate =>
    operations z.1 z.2 := by
  unfold operations cell
  checkFields

/-! ### Correctness on decoded data -/

private theorem covers {i : MPMFlowShopInstance} {l : List ℕ} (h : indices i l) :
    (∀ p < i.1.1, p ∈ l) ∧ ∀ j < i.1.2.1.length, j ∈ l := by
  have down : ∀ n ∈ l, ∀ m < n, m ∈ l := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨k, hk, he⟩ := h.2.2 _ hn (Nat.succ_pos _)
      have hn' : n ∈ l := Nat.succ.inj he ▸ hk
      intro m hm
      rcases Nat.lt_succ_iff.mp hm |>.eq_or_lt with rfl | hlt
      · exact hn'
      · exact ih hn' _ hlt
  obtain ⟨n, hn, he⟩ := h.2.1
  exact ⟨down _ h.1, down _ (he.symm ▸ hn)⟩

private theorem shape_iff {i : MPMFlowShopInstance} {l : List ℕ} (h : indices i l) :
    shape i l ↔ WellFormed i := by
  unfold shape WellFormed MPMWellFormed
  simp only [List.length_eq_zero_iff, ne_eq, List.nodup_iff_injective_getElem]
  refine and_congr_right fun _ => and_congr_right fun hl => and_congr_right fun _ => ?_
  have mem : ∀ p < i.2.length, p ∈ l := hl.symm ▸ (covers h).1
  constructor
  · intro e p q he
    have hp : p.val < i.2.length := by simpa using p.isLt
    have hq : q.val < i.2.length := by simpa using q.isLt
    apply Fin.ext
    apply e _ (mem _ hp) _ (mem _ hq) hp hq
    simpa [hp, hq] using he
  · intro e p _ q _ hp hq he
    have ep : p < (i.2.map List.toFinset).length := by simpa using hp
    have eq : q < (i.2.map List.toFinset).length := by simpa using hq
    exact congrArg Fin.val (e (a₁ := ⟨p, ep⟩) (a₂ := ⟨q, eq⟩) (by
      simpa [hp, hq] using he))

private abbrev Schedule (i : MPMFlowShopInstance) := Fin i.1.1 → Fin i.1.2.1.length → ℕ

private theorem accepts_sound {i : MPMFlowShopInstance} {c : Certificate} (h : accepts (i, c)) :
    WellFormed i ∧ MPMFlowShopThreeMachinesFeasible i := by
  obtain ⟨hi, hw, ho⟩ := h
  obtain ⟨hp, hj⟩ := covers hi
  let entry := fun (p : Fin i.1.1) (j : Fin i.1.2.1.length) =>
    ho p (hp p p.isLt) j (hj j j.isLt) p.isLt j.isLt
  let start : Schedule i := fun p j => cell c.2.1 p j
  let assign : Schedule i := fun p j => cell c.2.2.2 p j
  have fin (p j) : start p j + FlowShopScheduling.len i.1 p j = cell c.2.2.1 p j :=
    (entry p j).2.1
  refine ⟨(shape_iff hi).mp hw, start, assign, ⟨fun p j => (entry p j).1, ?_, ?_⟩, ?_⟩
  · intro p j q k hne he
    rw [fin, fin]
    exact ((entry p j).2.2.2 q (hp _ q.isLt) q.isLt).2 k (hj _ k.isLt) k.isLt
      (fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))) he
  · intro p hq j
    rw [fin]
    exact ((entry p j).2.2.2 _ (hp _ hq) hq).1 rfl
  · intro p j
    rw [fin]
    exact (entry p j).2.2.1

private def table {i : MPMFlowShopInstance} (f : Schedule i) : Table :=
  List.ofFn fun p => List.ofFn (f p)

private theorem cell_table {i : MPMFlowShopInstance} (f : Schedule i) (p j : ℕ)
    (hp : p < i.1.1) (hj : j < i.1.2.1.length) :
    cell (table (i := i) f) p j = f ⟨p, hp⟩ ⟨j, hj⟩ := by
  simp [cell, table, hp, hj]

private def certificate (i : MPMFlowShopInstance) (s a : Schedule i) : Certificate :=
  (List.range (max i.1.1 i.1.2.1.length + 1), table (i := i) s,
    table (i := i) fun p j => s p j + FlowShopScheduling.len i.1 p j, table (i := i) a)

private theorem accepts_complete {i : MPMFlowShopInstance} {s a : Schedule i}
    (hw : WellFormed i) (hs : IsMPMFlowShopSchedule i s a)
    (hd : ∀ p j, s p j + FlowShopScheduling.len i.1 p j ≤ i.1.2.2) :
    accepts (i, certificate i s a) := by
  have hi : indices i (certificate i s a).1 := by
    simp only [indices, certificate, List.mem_range]
    refine ⟨by omega, ⟨_, by omega, rfl⟩, fun n hn h => ⟨n - 1, by omega, by omega⟩⟩
  refine ⟨hi, (shape_iff hi).mpr hw, ?_⟩
  intro p _ j _ hp hj
  dsimp only [certificate]
  rw [cell_table _ p j hp hj, cell_table _ p j hp hj, cell_table _ p j hp hj]
  refine ⟨hs.1 _ _, rfl, hd _ _, ?_⟩
  intro q _ hq
  rw [cell_table _ q j hq hj]
  constructor
  · rintro rfl
    exact hs.2.2 ⟨p, hp⟩ hq ⟨j, hj⟩
  · intro k _ hk hne
    rw [cell_table _ q k hq hk, cell_table _ q k hq hk, cell_table _ q k hq hk]
    exact hs.2.1 ⟨p, hp⟩ ⟨j, hj⟩ ⟨q, hq⟩ ⟨k, hk⟩ (fun e => hne
      ⟨congrArg Fin.val (congrArg Prod.fst e), congrArg Fin.val (congrArg Prod.snd e)⟩)

/-! ### Size of the canonical witness -/

-- Bound each framed row separately, without any restriction on the input's representation.
private theorem table_size {i : MPMFlowShopInstance} {n : ℕ} (hr : i.1.1 ≤ n)
    (hj : i.1.2.1.length ≤ n) (f : Schedule i) (hf : ∀ p j, (f p j).size ≤ n) :
    (bitEncode (table (i := i) f)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  let rows := table (i := i) f
  have hrow : ∀ row ∈ rows, (bitEncode row).length ≤ n * (2 * n + 1) := by
    intro row h
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp h
    refine (list_nat_encode_length_le _ n ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact hf p j
    · rwa [List.length_ofFn]
  have hl : rows.length ≤ n := by simpa [rows, table] using hr
  exact (length_bitEncode_list_le hrow).trans (Nat.mul_le_mul_right _ hl)

private noncomputable def budget : Polynomial ℕ :=
  let n := Polynomial.X + 3
  let row := n * (2 * n + 1)
  let t := n * (2 * row + 1)
  2 * row + 1 + (2 * t + 1 + (2 * t + 1 + t))

private theorem certificate_size {x : List Bool} {i : MPMFlowShopInstance} {s a : Schedule i}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hs : IsMPMFlowShopSchedule i s a)
    (hd : ∀ p j, s p j + FlowShopScheduling.len i.1 p j ≤ i.1.2.2) :
    (bitEncode (certificate i s a)).length ≤ budget.eval x.length := by
  let n := x.length + 3
  have hμ := decoded_snd_list_length_le hx
  rw [hw.2.1] at hμ
  obtain ⟨b, μ, ex, hb, _⟩ := decoded_pair_parts hx
  have hb' := decoded_middle_list_length_le hb
  obtain ⟨m, rest, eb, _, hrest⟩ := decoded_pair_parts hb
  obtain ⟨jobs, d, er, _, hd'⟩ := decoded_pair_parts hrest
  have hk : i.1.2.2.size ≤ n := by
    have ed : decodeNat d = i.1.2.2 := Option.some.inj hd'
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ed,
      BinaryNatEncoding.length_encodeNat] at h
    simp only [n, ex, eb, er, List.length_append, length_delimit]
    omega
  have hj : i.1.2.1.length ≤ x.length := hb'.trans (by
    rw [ex, List.length_append, length_delimit]
    omega)
  have ht := table_size (i := i) (n := n) (by omega) (by omega)
  have hstart := ht s fun p j =>
    (Nat.size_le_size ((Nat.le_add_right _ _).trans (hd p j))).trans hk
  have hend := ht (fun p j => s p j + FlowShopScheduling.len i.1 p j)
    fun p j => (Nat.size_le_size (hd p j)).trans hk
  have hassign := ht a fun p j => by
    have hp : p.val < i.2.length := hw.2.1.symm ▸ p.isLt
    have hm : machineSet i p ∈ i.2 := by
      rw [machineSet, List.getD_eq_getElem _ _ hp]
      exact List.getElem_mem hp
    have ha := (hw.2.2.1 _ hm).2 _ (hs.1 p j)
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have idx := bounded_nat_list_encode_length_le (List.range (max i.1.1 i.1.2.1.length + 1)) n
    (by rw [List.length_range]; omega) (fun v hv => by rw [List.mem_range] at hv; omega)
  simp only [certificate, length_bitEncode_prod, budget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  have frame {u v : ℕ} (h : u ≤ v) : 2 * u + 1 ≤ 2 * v + 1 := by omega
  exact Nat.add_le_add (frame idx) (Nat.add_le_add (frame hstart)
    (Nat.add_le_add (frame hend) hassign))

/-- **MULTI-PURPOSE MACHINE FLOW SHOP WITH THREE MACHINES (`FMPM3||C_max`) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopThreeMachines_mem_NP :
    mpmFlowShopThreeMachinesDec ∈ Cslib.Complexity.NP := by
  classical
  have ht : PolyDecodable Table := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyDecodable MPMFlowShopInstance := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod ht polyDecodable_nat)) ht
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod ht (polyDecodable_prod ht ht))
  refine DecodedInputTests.mem_NP_of_checks (check := fun i c => accepts (i, c))
    (good := fun i => WellFormed i ∧ MPMFlowShopThreeMachinesFeasible i) hi hc budget
    (fun x => ?_) (checksIndices.and (checksShape.and checksOperations))
    (fun _ _ h => accepts_sound h) ?_
  · cases hx : bitDecode (α := MPMFlowShopInstance) x <;>
      simp [mpmFlowShopThreeMachinesDec, hx]
  · rintro x i hx ⟨hw, s, a, hs, hd⟩
    exact ⟨certificate i s a, accepts_complete hw hs hd, certificate_size hx hw hs hd⟩

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopThreeMachines
