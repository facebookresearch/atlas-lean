/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to two-machine makespan with one setup server

Reduce binary PARTITION to unit-setup scheduling. Each positive weight contributes a
job whose setup and processing take four times that weight. A one-tick shift between the
machines separates their setups, and the makespan bound forces equal loads.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan

open SingleServerTwoMachinesEqualSetupMakespan
  (IsSingleServerSchedule SingleServerTwoMachinesEqualSetupMakespanFeasible)
open BitstringEncoding Computability Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open scoped BigOperators

private theorem load_le {n K : ℕ} (a t : Fin n → ℕ) (S : Finset (Fin n))
    (ends : ∀ j ∈ S, t j + 4 * a j ≤ K)
    (disj : (S : Set (Fin n)).PairwiseDisjoint fun j => Finset.Ico (t j) (t j + 4 * a j)) :
    4 * (∑ j ∈ S, a j) ≤ K := by
  have contained : (S.biUnion fun j => Finset.Ico (t j) (t j + 4 * a j)) ⊆
      Finset.Ico 0 K := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hij).2.trans_le (ends j hj)⟩
  have h := Finset.card_le_card contained
  simpa [Finset.card_biUnion disj, Finset.mul_sum] using h

private theorem schedule_iff {n : ℕ} (a : Fin n → ℕ) (pos : ∀ j, 0 < a j) :
    (∃ μ : Fin n → Fin 2, ∃ t : Fin n → ℕ,
      IsSingleServerSchedule (fun _ => 1) (fun j => 4 * a j - 1) μ t ∧
      ∀ j, t j + 1 + (4 * a j - 1) ≤ 2 * (∑ k, a k) + 1) ↔
    ∃ S : Finset (Fin n), 2 * (∑ j ∈ S, a j) = ∑ j, a j := by
  classical
  have finish (t : Fin n → ℕ) (j : Fin n) :
      t j + 1 + (4 * a j - 1) = t j + 4 * a j := by
    have := pos j
    omega
  simp_rw [IsSingleServerSchedule, finish]
  constructor
  · rintro ⟨μ, t, ⟨_, machines⟩, deadline⟩
    let S := Finset.univ.filter (fun j => μ j = 0)
    have mem (j : Fin n) : j ∈ S ↔ μ j = 0 := by simp [S]
    have other (j : Fin n) (hj : j ∈ Sᶜ) : μ j = 1 := by
      have hn : μ j ≠ 0 := fun he => (Finset.mem_compl.mp hj) ((mem j).mpr he)
      have hn' : (μ j).val ≠ 0 := fun he => hn (Fin.ext he)
      have hb := (μ j).isLt
      apply Fin.ext
      change (μ j).val = 1
      omega
    have hS := load_le a t S (fun j _ => deadline j)
      (fun i hi j hj hne => machines i j hne (((mem i).mp hi).trans ((mem j).mp hj).symm))
    have hT := load_le a t Sᶜ (fun j _ => deadline j)
      (fun i hi j hj hne => machines i j hne ((other i hi).trans (other j hj).symm))
    have total := Finset.sum_add_sum_compl S a
    exact ⟨S, by omega⟩
  · rintro ⟨S, balance⟩
    let μ (j : Fin n) : Fin 2 := if j ∈ S then 0 else 1
    let lane (j : Fin n) := Finset.univ.filter (fun k => μ k = μ j)
    let earlier (j : Fin n) := (lane j).filter (· < j)
    let t (j : Fin n) := (μ j).val + 4 * (∑ k ∈ earlier j, a k)
    have hmem (j : Fin n) : j ∈ lane j := by simp [lane]
    have interval (j : Fin n) {T : Finset (Fin n)}
        (hT : insert j (earlier j) ⊆ T) :
        t j + 4 * a j ≤ (μ j).val + 4 * (∑ k ∈ T, a k) := by
      have hj : j ∉ earlier j := by simp [earlier]
      have h := Finset.sum_le_sum_of_subset (f := a) hT
      rw [Finset.sum_insert hj] at h
      dsimp [t]
      omega
    have before {i j : Fin n} (hij : i < j) (hm : μ i = μ j) :
        t i + 4 * a i ≤ t j := by
      have hs : insert i (earlier i) ⊆ earlier j := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [earlier, lane, hm, hij]
        · have ht := Finset.mem_filter.mp hk
          have he := (Finset.mem_filter.mp ht.1).2
          simp [earlier, lane, he.trans hm, ht.2.trans hij]
      simpa only [t, hm] using interval i hs
    have balance' : 2 * (∑ j ∈ Sᶜ, a j) = ∑ j, a j := by
      have := Finset.sum_add_sum_compl S a
      omega
    have lanes (j : Fin n) : lane j = if j ∈ S then S else Sᶜ := by
      ext k
      by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [lane, μ, hj, hk]
    refine ⟨μ, t, ⟨?_, ?_⟩, ?_⟩
    · intro i j hne
      refine Finset.disjoint_left.mpr fun x hi hj => ?_
      have ht : t i = t j := by
        have hi' := Finset.mem_Ico.mp hi
        have hj' := Finset.mem_Ico.mp hj
        omega
      by_cases hm : μ i = μ j
      · have hi' := pos i
        have hj' := pos j
        rcases lt_or_gt_of_ne hne with h | h
        · have := before h hm
          omega
        · have := before h hm.symm
          omega
      · have hval : (μ i).val ≠ (μ j).val := fun he => hm (Fin.ext he)
        have hi' := (μ i).isLt
        have hj' := (μ j).isLt
        dsimp [t] at ht
        omega
    · intro i j hne hm
      refine Finset.disjoint_left.mpr fun x hi hj => ?_
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      rcases lt_or_gt_of_ne hne with h | h
      · exact (hi'.2.trans_le (before h hm)).not_ge hj'.1
      · exact (hj'.2.trans_le (before h hm.symm)).not_ge hi'.1
    · intro j
      have hs : insert j (earlier j) ⊆ lane j :=
        Finset.insert_subset_iff.mpr ⟨hmem j, Finset.filter_subset _ _⟩
      have hend := interval j hs
      have hm := (μ j).isLt
      rw [lanes] at hend
      split at hend <;> omega

private def positives (xs : List ℕ) : List ℕ := xs.filter (fun a => decide (0 < a))

private theorem positives_sum (xs : List ℕ) : (positives xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | zero => simpa [positives] using ih
    | succ a => simpa [positives] using congrArg ((a + 1) + ·) ih

private theorem partition_positives (xs : List ℕ) :
    Partition.PartitionFeasible (positives xs) ↔ Partition.PartitionFeasible xs := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, he.trans (positives_sum xs)⟩
  · rintro ⟨s, hs, he⟩
    refine ⟨positives s, hs.filter _, ?_⟩
    simpa only [positives_sum] using he

private def instanceOf (xs : List ℕ) : ℕ × List ℕ × ℕ :=
  (1, (positives xs).map (fun a => 4 * a - 1), 2 * xs.sum + 1)

private theorem instanceOf_correct (xs : List ℕ) :
    singleServerTwoMachinesUnitSetupMakespanDec (bitEncode (instanceOf xs)) = true ↔
      Partition.PartitionFeasible xs := by
  classical
  let ys := positives xs
  have hpos (j : Fin ys.length) : 0 < ys.get j := by
    have hj := List.get_mem ys j
    change ys.get j ∈ xs.filter (fun a => decide (0 < a)) at hj
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have htotal : (∑ j : Fin ys.length, ys.get j) = xs.sum := by
    rw [← List.sum_ofFn, List.ofFn_get, positives_sum]
  have hlist : (List.finRange ys.length).map ys.get = ys := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hsub (w : ℕ) :
      (∃ s : List ℕ, s.Sublist ys ∧ s.sum = w) ↔
        ∃ S : Finset (Fin ys.length), ∑ j ∈ S, ys.get j = w := by
    have h := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange ys.length) ys.get w
    rw [hlist] at h
    simpa only [List.mem_finRange, implies_true, true_and] using h
  rw [← partition_positives xs]
  have hp : (∃ S : Finset (Fin ys.length), 2 * (∑ j ∈ S, ys.get j) = xs.sum) ↔
      Partition.PartitionFeasible ys := by
    have hys : ys.sum = xs.sum := positives_sum xs
    constructor
    · rintro ⟨S, he⟩
      obtain ⟨s, hs, hsum⟩ := (hsub _).mpr ⟨S, rfl⟩
      exact ⟨s, hs, by omega⟩
    · rintro ⟨s, hs, he⟩
      obtain ⟨S, hsum⟩ := (hsub _).mp ⟨s, hs, rfl⟩
      exact ⟨S, by omega⟩
  simp only [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, WellFormed, instanceOf,
    SingleServerTwoMachinesEqualSetupMakespan.WellFormed, and_true, true_and]
  let ps := ys.map (fun a => 4 * a - 1)
  let e : Fin ps.length ≃ Fin ys.length := finCongr (List.length_map _)
  change SingleServerTwoMachinesEqualSetupMakespanFeasible (1, ps, 2 * xs.sum + 1) ↔
    Partition.PartitionFeasible ys
  have get_job (j : Fin ps.length) : ps.get j = 4 * ys.get (e j) - 1 := by
    simp only [ps, e, finCongr_apply, List.get_eq_getElem, List.getElem_map, Fin.val_cast]
  have h := schedule_iff ys.get hpos
  rw [htotal] at h
  rw [← hp, ← h]
  constructor
  · rintro ⟨μ, t, ⟨server, machine⟩, deadline⟩
    refine ⟨μ ∘ e.symm, t ∘ e.symm, ⟨?_, ?_⟩, ?_⟩
    · intro i j hne
      exact server (e.symm i) (e.symm j) (e.symm.injective.ne hne)
    · intro i j hne hm
      simpa only [Function.comp_apply, get_job, e.apply_symm_apply] using
        machine (e.symm i) (e.symm j) (e.symm.injective.ne hne) hm
    · intro j
      simpa only [Function.comp_apply, get_job, e.apply_symm_apply] using deadline (e.symm j)
  · rintro ⟨μ, t, ⟨server, machine⟩, deadline⟩
    refine ⟨μ ∘ e, t ∘ e, ⟨?_, ?_⟩, ?_⟩
    · intro i j hne
      exact server (e i) (e j) (e.injective.ne hne)
    · intro i j hne hm
      simpa only [Function.comp_apply, get_job] using machine (e i) (e j) (e.injective.ne hne) hm
    · intro j
      simpa only [Function.comp_apply, get_job] using deadline (e j)

-- The states track a borrow, a pending zero, or copying the remaining bits.
private def predStep : Option Bool → Bool → Option Bool × List Bool
  | none, false => (none, [true])
  | none, true => (some false, [])
  | some false, b => (some true, [false, b])
  | some true, b => (some true, [b])

private theorem scan_predCopy (bs : List Bool) :
    scan predStep (fun _ => []) (some true) bs = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [scan, predStep, ih]

private theorem scan_pred (a : ℕ) :
    scan predStep (fun _ => []) none (encodeNat a) = encodeNat (a - 1) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hz : a = 0
    · subst a
      rfl
    · let m := a / 2
      have hm : m < a := by dsimp [m]; omega
      by_cases he : a % 2 = 0
      · have hmp : 0 < m := by dsimp [m]; omega
        have h : a = 2 * m := by dsimp [m]; omega
        have h' : a - 1 = 2 * (m - 1) + 1 := by omega
        rw [h', Karp.Emit3.encodeNat_bit1, h, Karp.Emit3.encodeNat_bit0 _ hmp]
        simp only [scan, predStep, List.singleton_append]
        exact congrArg (true :: ·) (ih m hm)
      · have h : a = 2 * m + 1 := by dsimp [m]; omega
        have h' : a - 1 = 2 * m := by omega
        rw [h', h, Karp.Emit3.encodeNat_bit1]
        by_cases hm0 : m = 0
        · rw [hm0]
          rfl
        · rw [Karp.Emit3.encodeNat_bit0 _ (Nat.pos_of_ne_zero hm0)]
          have hn : encodeNat m ≠ [] := fun hnil => hm0 (Karp.Emit3.encodeNat_eq_nil.mp hnil)
          cases hbs : encodeNat m with
          | nil => contradiction
          | cons b bs => simp [scan, predStep, scan_predCopy]

-- The empty binary payload denotes zero and contributes no job.
private def dropZero := blocks [] (fun b => [true, b])
  (fun last => if last.isSome then [false] else [])

private theorem dropZero_encode (xs : List ℕ) : dropZero (bitEncode xs) =
    bitEncode (positives xs) := by
  induction xs with
  | nil => exact blocks_nil _ _ _
  | cons a xs ih =>
    change dropZero (delimit (encodeNat a) ++ bitEncode xs) = _
    unfold dropZero at ih ⊢
    rw [blocks_frame, ih]
    cases a with
    | zero => simp [positives, show encodeNat 0 = [] from rfl]
    | succ k =>
      have hn : encodeNat (k + 1) ≠ [] := by
        simp [Karp.Emit3.encodeNat_eq_nil]
      have hl : (encodeNat (k + 1)).getLast?.isSome = true := by simpa using hn
      simp only [List.nil_append, hl, ↓reduceIte]
      change _ = delimit (encodeNat (k + 1)) ++ bitEncode (positives xs)
      rw [Karp.Emit3.delimit_eq, List.append_assoc]

private def predFrames := frameMap predStep (fun _ => []) none

private theorem predFrames_encode (xs : List ℕ) :
    predFrames (bitEncode xs) = bitEncode (xs.map (· - 1)) := by
  change frameMap predStep (fun _ => []) none ((xs.map encodeNat).map delimit).flatten =
    ((((xs.map (· - 1)).map encodeNat).map delimit).flatten)
  rw [frameMap_frames]
  simp only [List.map_map, Function.comp_def, scan_pred]

private def oddFrames := blocks [true, true] (fun b => [true, b]) (fun _ => [false])

private theorem oddFrames_encode (xs : List ℕ) :
    oddFrames (bitEncode xs) = bitEncode (xs.map (fun a => 2 * a + 1)) := by
  induction xs with
  | nil => exact blocks_nil _ _ _
  | cons a xs ih =>
    change oddFrames (delimit (encodeNat a) ++ bitEncode xs) =
      delimit (encodeNat (2 * a + 1)) ++ bitEncode (xs.map (fun a => 2 * a + 1))
    unfold oddFrames at ih ⊢
    rw [blocks_frame, ih, Karp.Emit3.encodeNat_bit1, delimit, Karp.Emit3.delimit_eq]
    simp only [List.cons_append, List.nil_append, List.append_assoc]

private def emit (x : List Bool) : List Bool :=
  delimit [true] ++
    (delimit (oddFrames (predFrames (dropZero (field false true x)))) ++
      true :: field true false x)

private theorem emit_poly : IsPolyTime emit := by
  have jobs : IsPolyTime (fun x => oddFrames (predFrames (dropZero (field false true x)))) :=
    (((polyField false true).comp (polyBlocks _ _ _)).comp
      (polyFrameMap predStep (fun _ => []) none)).comp (polyBlocks _ _ _)
  exact polyAppend (isPolyTime_const _) (polyAppend (jobs.comp polyDelimit)
    (polyAppend (isPolyTime_const [true]) (polyField true false)))

private theorem emit_encode (xs : List ℕ) :
    emit (Karp.encodeSS (xs.map (· * 2)) xs.sum) = bitEncode (instanceOf xs) := by
  simp only [emit, Karp.encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil]
  have enc (as : List ℕ) :
      as.flatMap (fun a => delimit (encodeNat a)) = bitEncode as := by
    change _ = ((as.map encodeNat).map delimit).flatten
    simp only [List.flatMap_def, List.map_map, Function.comp_def]
  rw [enc]
  rw [dropZero_encode, predFrames_encode, oddFrames_encode]
  have hjobs :
      (((positives (xs.map (· * 2))).map (· - 1)).map (fun a => 2 * a + 1)) =
        (positives xs).map (fun a => 4 * a - 1) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases a with
      | zero => simpa [positives] using ih
      | succ a =>
        have h : 2 * ((a + 1) * 2 - 1) + 1 = 4 * (a + 1) - 1 := by omega
        simpa [positives, h] using congrArg ((4 * (a + 1) - 1) :: ·) ih
  rw [hjobs, ← Karp.Emit3.encodeNat_bit1]
  let jobs := (positives xs).map (fun a => 4 * a - 1)
  let limit := 2 * xs.sum + 1
  unfold instanceOf
  change _ = delimit (bitEncode (1 : ℕ)) ++ bitEncode (jobs, limit)
  change _ = delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode jobs) ++ bitEncode limit)
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
  rw [show encodeNat 1 = [true] from rfl]

private def reduce (x : List Bool) : List Bool :=
  emit (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem reduce_correct (x : List Bool) :
    Karp.subsetSumDec x = singleServerTwoMachinesUnitSetupMakespanDec (reduce x) := by
  have canonical : ∃ xs : List ℕ, Partition.reduceFromSubsetSum x = bitEncode xs := by
    cases hd : Karp.SSVerify.decodeSS x with
    | none => exact ⟨[1], by rw [Partition.reduceFromSubsetSum, hd]⟩
    | some p =>
      obtain ⟨as, t⟩ := p
      exact ⟨Partition.fromSubsetSum as t, by rw [Partition.reduceFromSubsetSum, hd]⟩
  obtain ⟨xs, hxs⟩ := canonical
  rw [Partition.reduceFromSubsetSum_correct, reduce, hxs, Partition.reduceToSubsetSum,
    bitDecode_bitEncode, emit_encode, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  exact (instanceOf_correct xs).symm

/-- **SAT reduces to TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan
(`P2;S1|s_i=1|Cmax`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Kravchenko and Werner (1997); Hall, Potts and
Sriskandarajah (2000); as recorded in the Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerTwoMachinesUnitSetupMakespanDec
    := by
  obtain ⟨f, hc, he⟩ := Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  have hr : IsPolyTime reduce :=
    (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp emit_poly
  exact ⟨reduce ∘ f, hc.comp hr, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
