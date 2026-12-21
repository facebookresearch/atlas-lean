/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# SAT reduces to the two-machine unit robot flow shop with weighted late jobs

The reduction goes through binary PARTITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs

open RobotFlowShopUnitWeightedTardiness Finset

-- Reindex the flow-shop window bound by the finite job type.
private theorem windowWeight {n lo hi : ℕ} {t w : Fin n → ℕ} (S : Finset (Fin n))
    (sep : ∀ j k, j ≠ k → t j + w j ≤ t k ∨ t k + w k ≤ t j)
    (bounds : ∀ j ∈ S, lo ≤ t j ∧ t j + w j ≤ hi) :
    ∑ j ∈ S, w j ≤ hi - lo := by
  let extend (f : Fin n → ℕ) := Function.extend Fin.val f (fun _ => 0)
  have atJob (f : Fin n → ℕ) (j : Fin n) : extend f j.val = f j :=
    Fin.val_injective.extend_apply _ _ j
  have window (k) (hk : k ∈ S.image Fin.val) : lo ≤ extend t k ∧ extend t k + extend w k ≤ hi := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    simpa only [atJob] using bounds j hj
  have hc := FlowShop.capacity (idx := S.image Fin.val) (t := extend t) (a := extend w)
    (fun k hk => (window k hk).1) (fun k hk => (window k hk).2) (by
      intro j hj k hk h
      obtain ⟨u, _, rfl⟩ := mem_image.mp hj
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      simpa only [atJob] using sep u v (Fin.ne_of_val_ne h.ne))
  simpa only [sum_image Fin.val_injective.injOn, atJob] using hc

-- Use the two windows [0,b) and [b,2b) for the transports, then shift by one to allow
-- for the first machine. A zero-duration transport need not have a distinct start in the
-- window packing, so give each weightless job its own slot after both windows.
private theorem scheduleOfSplit {n b : ℕ} (w : Fin n → ℕ) (total : (List.ofFn w).sum = b * 2)
    {s : List ℕ} (hs : s.Sublist (List.ofFn w)) (hb : s.sum = b) :
    ∃ σ : Fin 2 → Fin n → ℕ, ∃ ρ : Fin n → ℕ, IsUnitRobotFlowShopSchedule w σ ρ ∧
      ∑ j ∈ univ.filter (fun j => b + 2 < σ 1 j + 1), w j ≤ b := by
  obtain ⟨starts, -, hw, hsep⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := b)
    (d := 2 * b) le_rfl (by omega) (by omega)
  let t (j : Fin n) := starts.getD j.val 0
  have valid (j : Fin n) : j.val < (List.ofFn w).length := by simp
  have entry (j : Fin n) : (List.ofFn w).getD j.val 0 = w j := by
    rw [List.getD_eq_getElem _ _ (valid j), List.getElem_ofFn]
  have window (j : Fin n) : t j + w j ≤ b ∨ b ≤ t j ∧ t j + w j ≤ 2 * b := by
    simpa only [t, entry, Nat.zero_le, true_and] using hw j (valid j)
  have sep (j k : Fin n) (hne : j ≠ k) : t j + w j ≤ t k ∨ t k + w k ≤ t j := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [t, entry] using hsep j (valid j) k (valid k) h
    · simpa only [t, entry] using (hsep k (valid k) j (valid j) h).symm
  let u (j : Fin n) := if w j = 0 then 2 * b + 1 + j.val else t j
  let σ (m : Fin 2) (j : Fin n) := if m = 0 then u j else u j + 1 + w j
  have ordered (j k : Fin n) (hne : j ≠ k) :
      (u j + w j ≤ u k ∧ u j < u k ∧ u j + w j < u k + w k) ∨
      (u k + w k ≤ u j ∧ u k < u j ∧ u k + w k < u j + w j) := by
    have := sep j k hne
    have := window j
    have := window k
    unfold u
    split_ifs <;> omega
  refine ⟨σ, fun j => u j + 1, ⟨⟨?_, fun _ => le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩, ?_⟩
  · intro m
    refine ⟨?_, fun _ _ h => h⟩
    intro j k he
    by_contra hne
    have := ordered j k hne
    unfold σ at he
    split at he <;> omega
  · intro j k hne
    have := ordered j k hne
    dsimp only
    omega
  · let late := univ.filter (fun j => b + 2 < σ 1 j + 1)
    rw [← sum_filter_of_ne (s := late) (f := w) (p := fun j => w j ≠ 0) (fun _ _ h => h)]
    have hc := windowWeight (lo := b) (hi := 2 * b) (late.filter (fun j => w j ≠ 0)) sep (by
      intro j hj
      obtain ⟨hj, hn⟩ := mem_filter.mp hj
      have hl := (mem_filter.mp hj).2
      simp only [σ, one_ne_zero, ↓reduceIte, u, hn] at hl
      have := window j
      omega)
    exact hc.trans (by omega)

-- The two machine operations leave exactly b units for on-time transports. Since each
-- transport lasts as long as its weight, the on-time and late jobs must each weigh b.
private theorem split_iff {n b : ℕ} (w : Fin n → ℕ) (total : (List.ofFn w).sum = b * 2) :
    (∃ σ : Fin 2 → Fin n → ℕ, ∃ ρ : Fin n → ℕ, IsUnitRobotFlowShopSchedule w σ ρ ∧
      ∑ j ∈ univ.filter (fun j => b + 2 < σ 1 j + 1), w j ≤ b) ↔
      ∃ s : List ℕ, s.Sublist (List.ofFn w) ∧ s.sum = b := by
  constructor
  · rintro ⟨σ, ρ, ⟨-, hρ, sep⟩, cost⟩
    let late := univ.filter (fun j => b + 2 < σ 1 j + 1)
    have early := windowWeight (lo := 1) (hi := b + 1) lateᶜ sep (by
      intro j hj
      have := hρ j
      simp only [late, mem_compl, mem_filter, mem_univ, true_and] at hj
      omega)
    have balance := sum_add_sum_compl late w
    rw [← Fin.sum_ofFn, total] at balance
    rw [List.ofFn_eq_map, List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)]
    change (∑ j ∈ late, w j) ≤ b at cost
    exact ⟨late, fun j _ => List.mem_finRange j, by omega⟩
  · rintro ⟨s, hs, hb⟩
    exact scheduleOfSplit w total hs hb

-- As in `CSLibExt.Computability.Complexity.Karp.WeightedTardyJobs`, a doubled entry is
-- both a duration and a weight. Here the common due date also covers two unit operations.
private def jobs (p : ℕ × List ℕ) : RobotFlowShopUnitWeightedTardinessInstance :=
  (p.2.map (fun a => (a, p.1 + 2, a)), p.1)

private theorem jobs_iff (xs : List ℕ) (b : ℕ) (total : xs.sum = b * 2) :
    RobotFlowShopUnitWeightedLateJobsFeasible (jobs (b, xs)) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  let i := jobs (b, xs)
  have row (j : Job i) : i.1.get j = (weight i j, b + 2, weight i j) := by
    have hj : i.1.get j ∈ xs.map (fun a => (a, b + 2, a)) := List.get_mem ..
    obtain ⟨a, -, ha⟩ := List.mem_map.mp hj
    rw [weight, ← ha]
  have times : transportTime i = weight i := funext fun j => congrArg Prod.fst (row j)
  have due (j : Job i) : dueDate i j = b + 2 := congrArg (fun a => a.2.1) (row j)
  have weights : List.ofFn (weight i) = xs := by
    change List.ofFn ((fun a : ℕ × ℕ × ℕ => a.2.2) ∘ i.1.get) = xs
    rw [← List.map_ofFn, List.ofFn_get]
    simp [i, jobs, Function.comp_def]
  have h := split_iff (b := b) (weight i) (by rwa [weights])
  rw [weights] at h
  change RobotFlowShopUnitWeightedLateJobsFeasible i ↔ _
  simp only [RobotFlowShopUnitWeightedLateJobsFeasible, times, due]
  exact h

open BitstringEncoding Partition
open Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem polyJobs : PolyRaw jobs := by
  have due : PolyRaw (fun p : (ℕ × List ℕ) × ℕ => p.1.1 + 2) :=
    ((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.succ).comp PolyRaw.succ
  exact (PolyRaw.listMap (f := fun p a => (a, p.1 + 2, a)) PolyRaw.snd
    (PolyRaw.snd.pair (due.pair PolyRaw.snd))).pair PolyRaw.fst

-- The PARTITION machine normalizes even noncanonical payloads. Its SUBSET-SUM output
-- is already the encoding of the sum paired with the list of doubled entries.
private theorem partitionReduction :
    Cslib.Complexity.PolyManyOneRed partitionDec robotFlowShopUnitWeightedLateJobsDec := by
  classical
  obtain ⟨f, hf, he⟩ := polyJobs
  have hp := polyIte (polyDecodable_list polyDecodable_nat _ polyId)
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf) (KeyTheorems.PHCollapse.polyConst [])
  refine ⟨_, hp, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some xs =>
    have ht : (xs.map (· * 2)).sum = xs.sum * 2 := by
      simpa using List.sum_map_mul_right xs id 2
    have enc : Cslib.Complexity.Karp.encodeSS (xs.map (· * 2)) xs.sum =
        bitEncode (xs.sum, xs.map (· * 2)) :=
      (Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS _ _).symm
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, Option.isSome_some, ↓reduceIte, Function.comp_apply,
      reduceToSubsetSum, enc, he, robotFlowShopUnitWeightedLateJobsDec, bitDecode_bitEncode]
    rw [decide_eq_true_eq, decide_eq_true_eq, and_iff_right (show WellFormed _ from trivial),
      jobs_iff _ _ ht, feasible_iff_doubled_sublist]

/-- **SAT reduces to F2;R1|p_ij=1;t_i|Σw_iU_i.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification, class `f_1ro`, citing
Knust (1999); robot model of Hurink and Knust (2001). -/
public theorem satDec_polyManyOneRed_robotFlowShopUnitWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopUnitWeightedLateJobsDec :=
  (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    partitionReduction

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedLateJobs
