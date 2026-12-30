/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to maximum lateness on two machines with unit setups and a single server

`satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMaxLateness` uses PARTITION.
Even job durations let the two machines use opposite parities for setup starts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness

open Finset BitstringEncoding Partition Cslib.Complexity
open Karp PolynomialEncoding.StreamScan PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyConst)
open DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Computability

section Helpers

private def job (d : ℕ) : ℕ × ℕ := (2 * d - 1, 0)

private def fits {n : ℕ} (w : Fin n → ℕ) (D : ℕ) : Prop :=
  ∃ μ : Fin n → Fin 2, ∃ t : Fin n → ℕ, Function.Injective t ∧
    (∀ i j, i ≠ j → μ i = μ j →
      Disjoint (Ico (t i) (t i + 2 * w i)) (Ico (t j) (t j + 2 * w j))) ∧
    ∀ i, t i + 2 * w i ≤ 2 * D + 1

private theorem transport (xs : List ℕ) (D : ℕ) (hp : ∀ x ∈ xs, 0 < x) :
    SingleServerTwoMachinesUnitSetupMaxLatenessFeasible (xs.map job, 2 * D + 1, 0) ↔
      fits xs.get D := by
  let e : Fin (xs.map job).length ≃ Fin xs.length := finCongr (List.length_map _)
  unfold SingleServerTwoMachinesUnitSetupMaxLatenessFeasible fits
  apply (e.arrowCongr (Equiv.refl (Fin 2))).exists_congr
  intro μ
  apply (e.arrowCongr (Equiv.refl ℕ)).exists_congr
  intro t
  have finish (i) : t i + 1 + ((xs.map job).get i).1 = t i + 2 * xs.get (e i) := by
    rw [List.get_eq_getElem, List.getElem_map]
    change t i + 1 + (2 * xs.get (e i) - 1) = _
    have := hp _ (List.get_mem xs (e i))
    omega
  have inj : (∀ i j, i ≠ j → Disjoint (Ico (t i) (t i + 1)) (Ico (t j) (t j + 1))) ↔
      Function.Injective (t ∘ e.symm) := by
    simp only [Nat.Ico_succ_singleton, disjoint_singleton]
    constructor
    · exact fun h i j he => e.symm.injective (by by_contra hn; exact h _ _ hn he)
    · intro h i j hne he
      exact hne (e.injective (h (by simpa using he : (t ∘ e.symm) (e i) = (t ∘ e.symm) (e j))))
  simp only [SingleServerTwoMachinesEqualSetupMakespan.IsSingleServerSchedule, and_assoc, finish,
    inj, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_def]
  refine and_congr Iff.rfl (and_congr (e.forall_congr fun i => e.forall_congr fun j => ?_)
    (e.forall_congr fun i => ?_))
  · simp
  · simp [job]

private theorem loads {n : ℕ} (w : Fin n → ℕ) (D : ℕ) (ht : ∑ i, w i = D * 2)
    (hp : ∀ i, 0 < w i) :
    fits w D ↔ ∃ S : Finset (Fin n), ∑ i ∈ S, w i = D := by
  constructor
  · rintro ⟨μ, t, -, hd, hb⟩
    let f (i) := Ico (t i) (t i + 2 * w i)
    have cap (U : Finset (Fin n)) (hu : ∀ i ∈ U, ∀ j ∈ U, μ i = μ j) :
        ∑ i ∈ U, w i ≤ D := by
      have pair : (U : Set (Fin n)).PairwiseDisjoint f :=
        fun i hi j hj h => hd i j h (hu i hi j hj)
      have sub : U.biUnion f ⊆ range (2 * D + 1) := by
        intro k hk
        obtain ⟨i, -, hi⟩ := mem_biUnion.mp hk
        exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le (hb i))
      have h := card_le_card sub
      simp only [card_biUnion pair, f, Nat.card_Ico, Nat.add_sub_cancel_left, ← mul_sum,
        card_range] at h
      omega
    let S := univ.filter fun i => μ i = 0
    have side (i) : i ∈ S ↔ μ i = 0 := by simp [S]
    have hl := cap S fun i hi j hj => ((side i).mp hi).trans ((side j).mp hj).symm
    have hr := cap Sᶜ fun i hi j hj => by
      have h := mt (side i).mpr (mem_compl.mp hi)
      have g := mt (side j).mpr (mem_compl.mp hj)
      omega
    have := sum_add_sum_compl S w
    exact ⟨S, by omega⟩
  · rintro ⟨S, hs⟩
    let μ (i : Fin n) : Fin 2 := if i ∈ S then 0 else 1
    let group (m : Fin 2) := univ.filter fun i => μ i = m
    have total (m : Fin 2) : ∑ i ∈ group m, w i = D := by
      have := sum_add_sum_compl S w
      by_cases hm : m = 0
      · rw [show group m = S by ext i; simp [group, μ, hm]]
        exact hs
      · have h1 : m = 1 := by omega
        rw [show group m = Sᶜ by ext i; simp [group, μ, h1]]
        omega
    let earlier (i) := (group (μ i)).filter (· < i)
    let t (i) := 2 * (∑ k ∈ earlier i, w k) + (μ i).val
    have bound (i) (U : Finset (Fin n)) (hi : i ∈ U) (hu : earlier i ⊆ U) :
        t i + 2 * w i ≤ 2 * (∑ k ∈ U, w k) + (μ i).val := by
      have h := sum_le_sum_of_subset (f := w) (insert_subset hi hu)
      rw [sum_insert (by simp [earlier])] at h
      unfold t
      omega
    have sep (i j) (hij : i < j) (he : μ i = μ j) : t i + 2 * w i ≤ t j := by
      have h := bound i (earlier j) (by simp [earlier, group, he, hij]) (by
        intro k hk
        obtain ⟨hk, hki⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨he ▸ hk, hki.trans hij⟩)
      rw [he] at h
      exact h
    refine ⟨μ, t, ?_, ?_, fun i => ?_⟩
    · intro i j h
      have he : μ i = μ j := by unfold t at h; omega
      rcases lt_trichotomy i j with hij | hij | hij
      · have := sep i j hij he
        specialize hp i
        omega
      · exact hij
      · have := sep j i hij he.symm
        specialize hp j
        omega
    · intro i j hne he
      apply disjoint_left.mpr
      intro k hi hj
      simp only [mem_Ico] at hi hj
      rcases lt_or_gt_of_ne hne with h | h
      · have := sep i j h he
        omega
      · have := sep j i h he.symm
        omega
    · have h := bound i (group (μ i)) (by simp [group]) (filter_subset _ _)
      rw [total] at h
      omega

private theorem feasible (xs : List ℕ) (D : ℕ) (ht : xs.sum = D * 2)
    (hp : ∀ x ∈ xs, 0 < x) :
    SingleServerTwoMachinesUnitSetupMaxLatenessFeasible (xs.map job, 2 * D + 1, 0) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = D := by
  have h := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get D
  rw [List.map_get_finRange] at h
  have hs : ∑ j, xs.get j = D * 2 := (Fin.sum_univ_getElem xs).trans ht
  rw [transport xs D hp, loads _ _ hs (fun i => hp _ (List.get_mem _ i)), h]
  simp

-- The scanner skips empty frames. For d > 0 the processing time is 2(d - 1) + 1.
-- State 0 starts a frame, 1 borrows, 2 delays a possible leading zero, and 3 copies.
private abbrev Bits := List Bool

private def digit (b : Bool) : Bits := [true, true, true, b]

private def step : Fin 4 × Bool → Bool → (Fin 4 × Bool) × Bits
  | (0, false), false => ((0, false), [])
  | (_, false), false => ((0, false), [true, false, false])
  | (0, false), true => ((1, true), digit true)
  | (2, false), true => ((3, true), digit false)
  | (q, false), true => ((q, true), [])
  | (1, true), false => ((1, false), digit true)
  | (1, true), true => ((2, false), [])
  | (_, true), b => ((3, false), digit b)

private def emit (q : Fin 4) := scan step (fun _ => []) (q, false)

private theorem emit_frame (p r : Bits) :
    emit 1 (delimit p ++ r) =
      delimit (delimit (CspVerify.decBits p)) ++ emit 0 r := by
  have copy (s : Bits) : emit 3 (delimit s ++ r) = delimit (delimit s) ++ emit 0 r := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      change digit b ++ emit 3 (delimit s ++ r) = digit b ++ (delimit (delimit s) ++ emit 0 r)
      rw [ih]
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | false =>
      change digit true ++ emit 1 (delimit p ++ r) =
        digit true ++ (delimit (delimit (CspVerify.decBits p)) ++ emit 0 r)
      rw [ih]
    | true =>
      cases p with
      | nil => rfl
      | cons b p =>
        change digit false ++ emit 3 (delimit (b :: p) ++ r) =
          digit false ++ (delimit (delimit (b :: p)) ++ emit 0 r)
        rw [copy]

private theorem emit_jobs (xs : List ℕ) :
    emit 0 (bitEncode xs) = bitEncode ((xs.filter (· != 0)).map job) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bitEncode_cons, BinaryNatEncoding.bitEncode_nat]
    cases x with
    | zero => exact ih
    | succ x =>
      rw [List.filter_cons_of_pos (by simp), List.map_cons, bitEncode_cons]
      have start (p : Bits) (h : p ≠ []) (r : Bits) :
          emit 0 (delimit p ++ r) = digit true ++ emit 1 (delimit p ++ r) := by
        cases p with
        | nil => contradiction
        | cons b p => rfl
      rw [start _ (by simp [Emit3.encodeNat_eq_nil]), emit_frame, CspVerify.decBits_encodeNat, ih]
      have he : bitEncode (job (x + 1)) = delimit (true :: encodeNat x) := by
        change delimit (encodeNat (2 * (x + 1) - 1)) ++ [] = _
        rw [List.append_nil, show 2 * (x + 1) - 1 = 2 * x + 1 by omega, Emit3.encodeNat_bit1]
      rw [he]
      rfl

-- With a zero total, a single setup suffices and keeps the instance nonempty.
private def output (x : Bits) : Bits :=
  let d := firstFrame x
  let jobs := if d.isEmpty then bitEncode ([(0, 0)] : List (ℕ × ℕ)) else emit 0 (afterFrame x)
  delimit jobs ++ delimit (true :: d)

private theorem polyOutput : IsPolyTime output := by
  have jobs := polyIte (polyFirstFrame.comp polyIsEmpty)
    (polyConst (bitEncode ([(0, 0)] : List (ℕ × ℕ))))
    (polyAfterFrame.comp (polyScan step (fun _ => []) (0, false)))
  exact polyPack jobs ((polyAppend (polyConst [true]) polyFirstFrame).comp polyDelimit)

private theorem output_eq (xs : List ℕ) (D : ℕ) :
    output (encodeSS xs D) = bitEncode
      ((if D = 0 then [(0, 0)] else (xs.filter (· != 0)).map job), 2 * D + 1, (0 : ℕ)) := by
  have code : encodeSS xs D = delimit (encodeNat D) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  rw [code, output, firstFrame_delimit, afterFrame_delimit, emit_jobs]
  have bound : bitEncode (2 * D + 1, (0 : ℕ)) = delimit (true :: encodeNat D) := by
    change delimit (encodeNat (2 * D + 1)) ++ [] = _
    rw [List.append_nil, Emit3.encodeNat_bit1]
  simp only [List.isEmpty_iff, Emit3.encodeNat_eq_nil]
  rw [← bound]
  split <;> rfl

private theorem correct (as : List ℕ) :
    singleServerTwoMachinesUnitSetupMaxLatenessDec
      (output (encodeSS (as.map (· * 2)) as.sum)) = true ↔ PartitionFeasible as := by
  classical
  rw [output_eq, singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq, feasible_iff_doubled_sublist]
  by_cases hz : as.sum = 0
  · rw [ite_eq_left hz, hz]
    refine iff_of_true ⟨by simp [WellFormed], fun _ => 0, fun _ => 0, ⟨?_, ?_⟩, ?_⟩
      ⟨[], List.nil_sublist _, rfl⟩
    · exact fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim
    · exact fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim
    · intro j
      have : j = 0 := Subsingleton.elim (α := Fin 1) j 0
      subst j
      decide
  · rw [ite_eq_right hz]
    let xs := (as.map (· * 2)).filter (· != 0)
    have ht : xs.sum = as.sum * 2 := by
      simpa [xs] using List.sum_map_mul_right as id 2
    have hp : ∀ x ∈ xs, 0 < x := fun _ h =>
      Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp h).2)
    have hw : xs ≠ [] := by
      intro he
      rw [he, List.sum_nil] at ht
      omega
    rw [and_iff_right (by change xs.map job ≠ []; simpa using hw), feasible xs _ ht hp]
    constructor
    · rintro ⟨ys, hy, he⟩
      exact ⟨ys, hy.trans List.filter_sublist, he⟩
    · rintro ⟨ys, hy, he⟩
      exact ⟨_, hy.filter (· != 0), by simpa using he⟩

end Helpers

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, maximum lateness
(`P2;S1|s_i=1|Lmax`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Hall, Potts and Sriskandarajah (2000), as recorded in the
Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerTwoMachinesUnitSetupMaxLatenessDec
    := by
  classical
  refine (partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨output ∘ reduceToSubsetSum, MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyOutput,
      fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have bad : singleServerTwoMachinesUnitSetupMaxLatenessDec (output noSS) = false := by
      rw [noSS, output_eq, Bool.eq_false_iff, ne_eq,
        singleServerTwoMachinesUnitSetupMaxLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
      simp [WellFormed]
    simp [partitionDec, hx, reduceToSubsetSum, bad]
  | some xs =>
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, decide_eq_true_eq, Function.comp_apply, reduceToSubsetSum,
      correct]

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMaxLateness
