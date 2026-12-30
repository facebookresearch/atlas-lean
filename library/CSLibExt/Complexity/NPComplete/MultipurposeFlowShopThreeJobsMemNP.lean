/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-job multipurpose flow shop belongs to NP

The certificate lists the stage indices and supplies three tables indexed by job and stage:
start times, finish times and machine indices. The verifier compares each finish time with
the binary sum of a start time and a duration. It need never iterate up to the deadline or
the machine count. The list must contain zero, stay below the stage count, and be closed under
successor below that count. Its order and any repetitions do not matter. Missing table entries
read as zero, so even a ragged table determines a total function on the operations. Conversely,
a feasible schedule gives rectangular tables and a certificate of at most `120 (|x| + 1)²` bits
for an input string `x`.

`Reads` and `Checks` track how to implement each part of the check on arbitrary decodable
payloads, including noncanonical binary naturals. The verifier separately checks decodability.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed IsMPMFlowShopSchedule completionTime)

private abbrev Bits := List Bool
private abbrev Instance := MultipurposeFlowShopThreeJobsInstance
private abbrev Table := List (List ℕ)

/-! ### The certificate check -/

-- Stage count, stage indices, starts, finishes and machines, respectively.
private abbrev Cert := ℕ × List ℕ × Table × Table × Table
private abbrev Data := Instance × Cert

private def cell (m : Table) (j s : ℕ) : ℕ := (m.getD j []).getD s 0

private def indices (n : ℕ) (l : List ℕ) : Prop :=
  0 ∈ l ∧ ∀ s ∈ l, s < n ∧ (s + 1 = n ∨ ∃ t ∈ l, s + 1 = t)

private def shape (i : Instance) (n : ℕ) (l : List ℕ) : Prop :=
  i.2.1.length = n ∧ i.2.2.1.length = 3 ∧ (∀ row ∈ i.2.2.1, row.length = n) ∧
  (∀ row ∈ i.2.1, ∀ k ∈ row, k < i.1) ∧ indices n l ∧
  ∀ s ∈ l, ∀ t ∈ l, (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t

private def operations (i : Instance) (l : List ℕ) (b e m : Table) : Prop :=
  ∀ j ∈ List.range 3, ∀ s ∈ l,
    cell m j s ∈ i.2.1.getD s [] ∧
    cell b j s + cell i.2.2.1 j s = cell e j s ∧ cell e j s ≤ i.2.2.2 ∧
    (∀ t ∈ l, s + 1 = t → cell e j s ≤ cell b j t) ∧
    ∀ k ∈ List.range 3, ∀ t ∈ l, cell m j s = cell m k t →
      (j = k ∧ s = t) ∨ Disjoint (Finset.Ico (cell b j s) (cell e j s))
        (Finset.Ico (cell b k t) (cell e k t))

private def accepts (z : Data) : Prop :=
  shape z.1 z.2.1 z.2.2.1 ∧ operations z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

private theorem checkAccepts : Checks accepts := by
  unfold accepts shape indices operations cell
  simp only [le_antisymm_iff (α := Finset ℕ), Finset.subset_iff, List.mem_toFinset,
    ← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff, le_max_iff]
  repeat' first
    | apply Checks.and
    | apply Checks.or
    | apply Checks.imp
    | apply Checks.all
    | apply Checks.any
    | apply Checks.mem
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | apply Decoded.Test.le
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Readable.get
    | apply Decoded.Readable.add
    | exact Reads.const _

/-! ### Reading a schedule from the tables and conversely -/

private theorem indices.mem_iff {n : ℕ} {l : List ℕ} (h : indices n l) (s : ℕ) : s ∈ l ↔ s < n := by
  refine ⟨fun hs => (h.2 s hs).1, fun hs => ?_⟩
  induction s with
  | zero => exact h.1
  | succ s ih =>
    rcases (h.2 s (ih (by omega))).2 with he | ⟨t, ht, rfl⟩
    · omega
    · exact ht

private theorem shape_iff (i : Instance) (n : ℕ) (l : List ℕ) :
    shape i n l ↔ i.2.1.length = n ∧ indices n l ∧ WellFormed i := by
  unfold shape WellFormed StagesWellFormed
  constructor
  · rintro ⟨h, hj, hr, hk, hi, hs⟩
    have hp := (hi.mem_iff 0).1 hi.1
    refine ⟨h, hi, ⟨List.ne_nil_of_length_pos (by omega), hk, ?_⟩, hj,
      fun row hm => (hr row hm).trans h.symm⟩
    apply List.nodup_iff_injective_getElem.mpr
    intro s t he
    have h₁ : s.val < i.2.1.length := by simpa using s.isLt
    have h₂ : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    apply hs _ ((hi.mem_iff _).2 (h ▸ h₁)) _ ((hi.mem_iff _).2 (h ▸ h₂))
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using he
  · rintro ⟨h, hi, ⟨-, hk, hd⟩, hj, hr⟩
    refine ⟨h, hj, fun row hm => (hr row hm).trans h, hk, hi, ?_⟩
    intro s hs t ht he
    have h₁ : s < i.2.1.length := h.symm ▸ (hi.mem_iff _).1 hs
    have h₂ : t < i.2.1.length := h.symm ▸ (hi.mem_iff _).1 ht
    apply (hd.getElem_inj_iff (hi := by simpa using h₁) (hj := by simpa using h₂)).mp
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using he

private theorem operations_iff {i : Instance} {l : List ℕ} (hw : WellFormed i)
    (hi : indices i.2.1.length l) (b e m : Table) :
    operations i l b e m ↔ ∀ (j : Job i) (s : Stage i),
      cell m j s ∈ i.2.1.get s ∧ cell b j s + processingTime i j s = cell e j s ∧
      cell e j s ≤ i.2.2.2 ∧
      (∀ t : Stage i, s.val + 1 = t.val → cell e j s ≤ cell b j t) ∧
      ∀ (k : Job i) (t : Stage i), cell m j s = cell m k t →
        (j.val = k.val ∧ s.val = t.val) ∨ Disjoint (Finset.Ico (cell b j s) (cell e j s))
          (Finset.Ico (cell b k t) (cell e k t)) := by
  have jobs (P : ℕ → Prop) : (∀ j ∈ List.range 3, P j) ↔ ∀ j : Job i, P j.val := by
    simp only [List.mem_range, Job, Fin.forall_iff, hw.2.1]
  have stages (P : ℕ → Prop) : (∀ s ∈ l, P s) ↔ ∀ s : Stage i, P s.val := by
    simp only [hi.mem_iff, Stage, Fin.forall_iff]
  have μ (s : Stage i) : i.2.1.getD s.val [] = i.2.1.get s :=
    List.getD_eq_getElem _ _ s.isLt
  have p (j : Job i) (s : Stage i) : cell i.2.2.1 j s = processingTime i j s := by
    rw [cell, List.getD_eq_getElem _ _ j.isLt]; rfl
  simp only [operations, jobs, stages, μ, p]

private theorem sound {i : Instance} {c : Cert} (h : accepts (i, c)) :
    WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i := by
  obtain ⟨n, l, b, e, m⟩ := c
  obtain ⟨hs, ho⟩ := h
  obtain ⟨rfl, hi, hw⟩ := (shape_iff i n l).mp hs
  have ok := (operations_iff hw hi b e m).mp ho
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨cell m j s, hw.1.2.1 _ (List.get_mem _ s) _ (ok j s).1⟩
  refine ⟨hw, fun j s => cell b j s, a, ⟨fun j s => (ok j s).1, ?_, ?_⟩, ?_⟩
  · intro j s ht
    rw [(ok j s).2.1]
    exact (ok j s).2.2.2.1 ⟨_, ht⟩ rfl
  · intro j s k t hne he
    rw [(ok j s).2.1, (ok k t).2.1]
    exact ((ok j s).2.2.2.2 k t (congrArg Fin.val he)).resolve_left fun h =>
      hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · intro j
    apply Finset.sup_le
    intro s _
    exact (ok j s).2.1.trans_le (ok j s).2.2.1

private def table {n r : ℕ} (f : Fin n → Fin r → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (f j)

private theorem cell_table {n r : ℕ} (f : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (table f) j s = f j s := by
  simp [cell, table, List.getD]

private def certificate (i : Instance) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin i.1) : Cert :=
  (i.2.1.length, List.range i.2.1.length, table σ,
    table fun j s => σ j s + processingTime i j s, table fun j s => (a j s).val)

private theorem complete {i : Instance} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (hs : IsMPMFlowShopSchedule i.1 i.2.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    accepts (i, certificate i σ a) := by
  have hi : indices i.2.1.length (List.range i.2.1.length) := by
    refine ⟨List.mem_range.mpr (List.length_pos_iff.mpr hw.1.1), fun s hs => ?_⟩
    have h := List.mem_range.mp hs
    refine ⟨h, ?_⟩
    rcases Nat.eq_or_lt_of_le h with he | hl
    · exact Or.inl he
    · exact Or.inr ⟨_, List.mem_range.mpr hl, rfl⟩
  refine ⟨(shape_iff _ _ _).mpr ⟨rfl, hi, hw⟩, (operations_iff hw hi _ _ _).mpr ?_⟩
  simp only [certificate, cell_table]
  intro j s
  refine ⟨hs.1 j s, trivial, le_trans (Finset.le_sup (f := fun t => σ j t + processingTime i j t)
    (Finset.mem_univ s)) (hk j), ?_, ?_⟩
  · intro t ht
    have hlt : s.val + 1 < i.2.1.length := ht.symm ▸ t.isLt
    have he : (⟨s.val + 1, hlt⟩ : Stage i) = t := Fin.ext ht
    exact he ▸ hs.2.1 j s hlt
  · intro k t ha
    by_cases he : (j, s) = (k, t)
    · cases Prod.mk.inj he with
      | intro hj ht => exact .inl ⟨congrArg Fin.val hj, congrArg Fin.val ht⟩
    · exact .inr (hs.2.2 j s k t he (Fin.ext ha))

/-! ### A quadratic bound for the canonical witness -/

private theorem table_bound {n r y : ℕ} (f : Fin n → Fin r → ℕ) (hr : r ≤ y)
    (h : ∀ j s, (f j s).size ≤ y) :
    (bitEncode (table f)).length ≤ n * (2 * (y * (2 * y + 1)) + 1) := by
  apply Decoded.list_bound (m := n) (a := y * (2 * y + 1)) (by simp [table])
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  apply Decoded.list_bound (m := y) (a := y) (by simpa using hr)
  intro v hv
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hv
  rw [BinaryNatEncoding.length_bitEncode]
  exact h j s

private theorem input_sizes {i : Instance} {x : Bits} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  have bound (b : Bits) (k : ℕ) (h : bitDecode b = some k) : k.size ≤ b.length + 1 := by
    have e : decodeNat b = k := Option.some.inj h
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨m, μ, p, d⟩ := i
  obtain ⟨u, v, rfl, hm, hv⟩ := decoded_pair_parts hx
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hv
  obtain ⟨c, w, rfl, -, hd⟩ := decoded_pair_parts hb
  have := bound u m hm
  have := bound w d hd
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_bound {i : Instance} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (certificate i σ a)).length ≤ 120 * (x.length + 1) ^ 2 := by
  let y := x.length + 1
  have hr : i.2.1.length ≤ y := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  have hsize : i.2.1.length.size ≤ y := (size_le_self _).trans hr
  have hl := bounded_nat_list_encode_length_le (List.range i.2.1.length) y
    (by simpa using hr) fun _ hs => (List.mem_range.mp hs).trans_le hr
  obtain ⟨hm, hd⟩ := input_sizes hx
  have h (j : Job i) (s : Stage i) : σ j s + processingTime i j s ≤ i.2.2.2 :=
    (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hk j)
  have hb := table_bound σ hr fun j s =>
    (Nat.size_le_size ((Nat.le_add_right _ _).trans (h j s))).trans hd
  have he := table_bound (fun j s => σ j s + processingTime i j s) hr fun j s =>
    (Nat.size_le_size (h j s)).trans hd
  have ha := table_bound (fun j s => (a j s).val) hr fun j s =>
    (Nat.size_le_size (a j s).isLt.le).trans hm
  simp only [hw.2.1] at hb he ha
  change _ ≤ 120 * y ^ 2
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hpoly : 2 * y + 32 * (y * (2 * y + 1)) + 19 ≤ 120 * y ^ 2 := by nlinarith
  omega

/-- **`FMPM|n = 3|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeFlowShopThreeJobs_mem_NP :
    multipurposeFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have nat := polyDecodable_nat
  have ns := polyDecodable_list nat
  have rows := polyDecodable_list ns
  have hi : PolyDecodable Instance := polyDecodable_prod nat
    (polyDecodable_prod rows (polyDecodable_prod rows nat))
  have hc : PolyDecodable Cert := polyDecodable_prod nat (polyDecodable_prod ns
    (polyDecodable_prod rows (polyDecodable_prod rows rows)))
  refine mem_NP_of_checks (check := fun i c => accepts (i, c))
    (good := fun i => WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i)
    hi hc (Polynomial.C 120 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checkAccepts
    (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [multipurposeFlowShopThreeJobsDec, hx]
  · obtain ⟨hw, σ, a, hs, hk⟩ := hg
    exact ⟨certificate i σ a, complete hw hs hk, by simpa using certificate_bound hx hw a hk⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
