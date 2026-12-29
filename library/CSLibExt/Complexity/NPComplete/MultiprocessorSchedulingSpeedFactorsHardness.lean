/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactorsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# SAT reduces to multiprocessor scheduling with speed factors

Use two unit-speed processors. The PARTITION membership map computes both the sum `d` of
its input and the list of doubled entries. Discard zeros, since task lengths must be positive.
For `d > 0` both processors must carry exactly `d` units of work to meet deadline `d`.
For `d = 0` there is no work, so we may raise the deadline to one.

The split adapts `split_iff` in `CSLibExt.Complexity.NPComplete.VectorBinPackingHardness`;
the argument for dropping zero weights follows `twoWindowShop_feasible_iff` in
`CSLibExt.Complexity.NPComplete.JobShopScheduling.Hardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors

open BitstringEncoding ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def twoMachines (xs : List ℕ) (d : ℕ) : MultiprocessorSchedulingSpeedFactorsInstance :=
  (xs, [(1, 1), (1, 1)], max d 1)

-- Split positions, not values: equal entries may need to go to different processors.
private theorem feasible_twoMachines (xs : List ℕ) (d : ℕ) (ht : xs.sum = d * 2) :
    MultiprocessorSchedulingSpeedFactorsFeasible (twoMachines xs d) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = d := by
  have unit : ∀ p : Fin 2, speed (twoMachines xs d) p = 1 := by
    simp [Fin.forall_fin_two, speed, twoMachines]
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) xs.get d
  rw [List.map_get_finRange] at sub
  simp only [List.mem_finRange, implies_true, true_and] at sub
  have total : ∑ j, xs.get j = d * 2 := by rw [← Fin.sum_ofFn, List.ofFn_get, ht]
  rw [sub]
  change (∃ f : Fin xs.length → Fin 2, ∀ p,
    (∑ j ∈ univ.filter (fun j => f j = p), (xs.get j : ℚ)) / speed (twoMachines xs d) p ≤
      (max d 1 : ℕ)) ↔ _
  simp only [unit, div_one, ← Nat.cast_sum, Nat.cast_le, Fin.forall_fin_two]
  constructor
  · rintro ⟨f, h₀, h₁⟩
    have h := sum_fiberwise univ f xs.get
    rw [Fin.sum_univ_two, total] at h
    exact ⟨univ.filter (fun j => f j = 0), by omega⟩
  · rintro ⟨S, hS⟩
    have hc := S.sum_add_sum_compl xs.get
    rw [total, hS] at hc
    refine ⟨fun j => if j ∈ S then 0 else 1, ?_⟩
    have h₀ : univ.filter (fun j => (if j ∈ S then 0 else 1 : Fin 2) = 0) = S := by
      ext; simp
    have h₁ : univ.filter (fun j => (if j ∈ S then 0 else 1 : Fin 2) = 1) = Sᶜ := by
      ext; simp
    rw [h₀, h₁, hS]
    omega

private def ofPartition (as : List ℕ) : MultiprocessorSchedulingSpeedFactorsInstance :=
  twoMachines ((as.map (· * 2)).filter (· != 0)) as.sum

private theorem ofPartition_correct (as : List ℕ) :
    (WellFormed (ofPartition as) ∧ MultiprocessorSchedulingSpeedFactorsFeasible (ofPartition as)) ↔
      Partition.PartitionFeasible as := by
  have hw : WellFormed (ofPartition as) := by
    simp [WellFormed, ofPartition, twoMachines, MultiprocessorScheduling.WellFormed,
      toMultiprocessorScheduling, Nat.pos_iff_ne_zero]
  have ht : ((as.map (· * 2)).filter (· != 0)).sum = as.sum * 2 := by
    simpa using List.sum_map_mul_right as id 2
  rw [and_iff_right hw, ofPartition, feasible_twoMachines _ _ ht,
    Partition.feasible_iff_doubled_sublist]
  exact ⟨fun ⟨s, hs, he⟩ => ⟨s, hs.trans List.filter_sublist, he⟩,
    fun ⟨s, hs, he⟩ => ⟨_, hs.filter (· != 0), (List.sum_filter_bne_zero s).trans he⟩⟩

private theorem poly_ofPartition : PolyRaw ofPartition := by
  -- The encoding of a target followed by SUBSET-SUM items is also a pair encoding.
  have both : PolyRaw (fun as : List ℕ => (as.sum, as.map (· * 2))) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun as => ?_⟩
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
    exact (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm
  have pos : PolyRaw (fun xs : List ℕ => xs.filter (· != 0)) := by
    have isZero : PolyRaw (fun p : List ℕ × ℕ => decide (p.2 = 0)) :=
      (PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq
    refine (PolyRaw.listFlatMap (f := fun _ n => if decide (n = 0) then [] else [n])
      PolyRaw.id (isZero.ite PolyRaw.nil PolyRaw.snd.singleton)).congr fun xs => ?_
    simp only [decide_eq_true_eq]
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases hx : x = 0 <;> simp [hx, ih]
  have deadline : PolyRaw (fun d : ℕ => max d 1) := by
    have zero := (PolyRaw.id.pair (PolyRaw.const 0)).comp PolyRaw.natEq
    refine (zero.ite (PolyRaw.const 1) PolyRaw.id).congr fun d => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  exact ((both.comp PolyRaw.snd).comp pos).pair
    ((PolyRaw.const [(1, 1), (1, 1)]).pair ((both.comp PolyRaw.fst).comp deadline))

-- A decoding failure produces no processors, hence a malformed scheduling instance.
private def fromPartition (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim ([], [], 0) ofPartition)

private theorem fromPartition_correct (x : List Bool) :
    Partition.partitionDec x = multiprocessorSchedulingSpeedFactorsDec (fromPartition x) := by
  classical
  unfold Partition.partitionDec multiprocessorSchedulingSpeedFactorsDec fromPartition
  rw [bitDecode_bitEncode]
  cases h : bitDecode (α := List ℕ) x with
  | none => simp [WellFormed, MultiprocessorScheduling.WellFormed, toMultiprocessorScheduling]
  | some as =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (ofPartition_correct as).symm

/-- **SAT reduces to MULTIPROCESSOR SCHEDULING WITH SPEED FACTORS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM MULTIPROCESSOR SCHEDULING WITH
SPEED FACTORS; Garey and Johnson (1978); Garey and Johnson (1979), [SS8]. -/
public theorem satDec_polyManyOneRed_multiprocessorSchedulingSpeedFactors :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorSchedulingSpeedFactorsDec := by
  have hp : IsPolyTime fromPartition :=
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) poly_ofPartition ([], [], 0)).comp
      KeyTheorems.PHCollapse.polyEncode
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fromPartition, hp, fromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingSpeedFactors
