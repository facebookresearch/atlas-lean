/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespanDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Sigma.Basic

/-!
# SAT reduces to two-machine multipurpose scheduling with a makespan bound

For a PARTITION list of sum `D`, double each entry and let the corresponding operation run
on either machine. Both machines must finish by `D`. We use the two-window argument of
`CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling`, with an extra step for
zero-length operations: these need not be separated from other operations in an MPM schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance MPMWellFormed Operation opLength eligible)
open BitstringEncoding Cslib.Complexity PolynomialEncoding PolynomialEncoding.FrameLoop

private def shop (ds : List ℕ) (D : ℕ) : MPMJobShopInstance :=
  (2, ds.map (fun d => [(d, [1, 2])]), D)

private theorem shop_wellFormed (ds : List ℕ) (D : ℕ) : WellFormed (shop ds D) := by
  simp [WellFormed, MPMWellFormed, shop]

private theorem operation_data {ds : List ℕ} {D : ℕ} (t : Operation (shop ds D)) :
    opLength (shop ds D) t = ds.getD t.1.val 0 ∧ eligible (shop ds D) t = [1, 2] := by
  rcases t with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
  simp [shop] at hj hk
  obtain rfl : k = 0 := by omega
  simp [opLength, eligible, shop, hj]

private theorem feasible_iff {ds : List ℕ} {D : ℕ} (ht : ds.sum = 2 * D) :
    MultipurposeParallelTwoMachinesMakespanFeasible (shop ds D) ↔
      ∃ s : List ℕ, s.Sublist ds ∧ s.sum = D := by
  let i := shop ds D
  have one (j : Fin i.2.1.length) : (i.2.1.get j).length = 1 :=
    (shop_wellFormed ds D).2 _ (List.get_mem _ j)
  have size : i.2.1.length = ds.length := List.length_map _
  constructor
  · rintro ⟨a, σ, ⟨ha, hsep, -⟩, hend⟩
    let op (j : ℕ) (hj : j < ds.length) : Operation i :=
      ⟨⟨j, size.symm ▸ hj⟩, ⟨0, by rw [one]; decide⟩⟩
    -- Serialize the machines, moving every empty interval to the start of the first window.
    let start (j : ℕ) :=
      if hj : j < ds.length then
        if ds.getD j 0 = 0 then 0
        else if a (op j hj) = 1 then σ (op j hj) else D + σ (op j hj)
      else 0
    have duration (j) (hj : j < ds.length) : opLength i (op j hj) = ds.getD j 0 :=
      (operation_data (op j hj)).1
    have finish (j : ℕ) (hj : j < ds.length) : σ (op j hj) + ds.getD j 0 ≤ D := by
      rw [← duration j hj]
      exact hend (op j hj)
    refine FlowShop.sublist_of_two_windows (r := D) ht start ?_ ?_ ?_
    · intro j hj
      have := finish j hj
      simp only [start, dite_eq_left hj]
      split_ifs <;> omega
    · intro j hj
      have := finish j hj
      simp only [start, dite_eq_left hj]
      split_ifs <;> omega
    · intro j hj k hk hjk
      simp only [start, dite_eq_left hj, dite_eq_left hk]
      by_cases hj0 : ds.getD j 0 = 0
      · rw [ite_eq_left hj0, hj0]
        exact Or.inl (Nat.zero_le _)
      by_cases hk0 : ds.getD k 0 = 0
      · rw [ite_eq_left hk0, hk0]
        exact Or.inr (Nat.zero_le _)
      rw [ite_eq_right hj0, ite_eq_right hk0]
      have ej := finish j hj
      have ek := finish k hk
      have machines (l) (hl : l < ds.length) : a (op l hl) = 1 ∨ a (op l hl) = 2 := by
        simpa [(operation_data (op l hl)).2] using ha (op l hl)
      have mj := machines j hj
      have mk := machines k hk
      have sep := hsep (op j hj) (op k hk) (fun h => hjk.ne (congrArg (·.1.val) h))
      rw [duration j hj, duration k hk] at sep
      by_cases he : a (op j hj) = a (op k hk)
      · have := sep he (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hk0)
        rw [he]
        split <;> omega
      · split_ifs <;> omega
  · rintro ⟨s, hs, he⟩
    obtain ⟨t, -, hwin, hsep⟩ := FlowShop.placeSublist hs (l := 0) (b := D) (r := D)
      (d := 2 * D) le_rfl (by omega) (by omega)
    -- Fold the two windows onto the machines, breaking ties at D in favor of machine 2.
    let u (o : Operation i) := t.getD o.1.val 0
    have lt (o : Operation i) : o.1.val < ds.length := size ▸ o.1.isLt
    have single (j : Fin i.2.1.length) : Subsingleton (Fin (i.2.1.get j).length) := by
      rw [one]
      infer_instance
    refine ⟨fun o => if u o < D then 1 else 2, fun o => if u o < D then u o else u o - D,
      ⟨?_, ?_, ?_⟩, ?_⟩
    · intro o
      by_cases h : u o < D <;> simp [(operation_data o).2, h]
    · intro o p hop hm _ _
      have hn : o.1.val ≠ p.1.val := fun h => hop (Sigma.fst_injective (Fin.ext h))
      have sep : u o + ds.getD o.1.val 0 ≤ u p ∨ u p + ds.getD p.1.val 0 ≤ u o := by
        rcases lt_or_gt_of_ne hn with h | h
        · exact hsep _ (lt o) _ (lt p) h
        · exact (hsep _ (lt p) _ (lt o) h).symm
      rw [(operation_data o).1, (operation_data p).1]
      dsimp only at hm ⊢
      split_ifs at hm ⊢ <;> omega
    · intro j k k' hk
      rw [Subsingleton.elim k k'] at hk
      omega
    · intro o
      have hw := hwin _ (lt o)
      rw [(operation_data o).1]
      change (if u o < D then u o else u o - D) + ds.getD o.1.val 0 ≤ D
      unfold u
      split <;> omega

-- The PARTITION membership machine writes the sum and doubled entries as one encoded pair.
private theorem poly_shop : PolyRaw (fun xs : List ℕ => shop (xs.map (· * 2)) xs.sum) := by
  have sizes : PolyRaw (fun xs : List ℕ => (xs.sum, xs.map (· * 2))) := by
    refine ⟨Partition.reduceToSubsetSum, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum,
      fun xs => ?_⟩
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode, PolyRaw.encode_pair,
      DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  have jobs : PolyRaw (fun p : ℕ × List ℕ => p.2.map fun d => [(d, [1, 2])]) :=
    PolyRaw.listMap (h := fun p : ℕ × List ℕ => p.2) (f := fun _ d => [(d, [1, 2])])
      PolyRaw.snd (PolyRaw.singleton (PolyRaw.pair PolyRaw.snd (PolyRaw.const [1, 2])))
  exact sizes.comp (PolyRaw.pair (PolyRaw.const 2) (jobs.pair PolyRaw.fst))

/-- **SAT reduces to `PMPM2||C_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8] (`m = 2`), and Lenstra,
Rinnooy Kan and Brucker (1977), via the case `μᵢ = {M₁, M₂}`; Brucker (2007), Chapter 10. -/
public theorem satDec_polyManyOneRed_multipurposeParallelTwoMachinesMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelTwoMachinesMakespanDec := by
  classical
  -- Bad PARTITION framing maps to an instance with the wrong machine count.
  have hp := PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) poly_shop (0, [], 0)
  refine (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, hp.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [Function.comp_apply, Partition.partitionDec,
    multipurposeParallelTwoMachinesMakespanDec, bitDecode_bitEncode]
  cases hd : bitDecode (α := List ℕ) x with
  | none => simp [WellFormed, MPMWellFormed]
  | some xs =>
    have ht : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [mul_comm] using List.sum_map_mul_right xs id 2
    simp [shop_wellFormed, feasible_iff ht, Partition.feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesMakespan
