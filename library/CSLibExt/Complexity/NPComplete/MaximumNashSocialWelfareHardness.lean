/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to maximum Nash social welfare with additive valuations

Source: `MaximumNashSocialWelfareDefs` for the problem and the PARTITION construction.
For weights of sum `S = 2 * b`, give two agents the same weights and ask for product at
least `b * b`. The utilities sum to `S`, so the product reaches the threshold exactly at
an equal split.

The composition follows `JobShopScheduling.Hardness` and
`TwoMachineOpenShopEqualDelaysHardness`. The map `Partition.reduceToSubsetSum` doubles
each weight and supplies the original sum as `b`, avoiding rounding even for odd totals.
On malformed input it supplies the empty list with `b = 1`, an impossible threshold.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

open BitstringEncoding Partition
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private def twoAgents (b : ℕ) (xs : List ℕ) : MaximumNashSocialWelfareInstance :=
  (xs.length, [xs, xs], b * b)

private theorem reaches_iff {u v b : ℕ} (total : u + v = 2 * b) : b * b ≤ u * v ↔ u = b := by
  constructor
  · intro h
    zify at total h ⊢
    by_contra hne
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · intro hu
    rw [hu, show v = b by omega]

private theorem twoAgents_iff {xs : List ℕ} {b : ℕ} (total : xs.sum = 2 * b) :
    (WellFormed (twoAgents b xs) ∧ MaximumNashSocialWelfareFeasible (twoAgents b xs)) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  have wf : WellFormed (twoAgents b xs) := by simp [WellFormed, twoAgents]
  have share (f : Fin xs.length → Fin 2) (a : Fin 2) :
      utility (twoAgents b xs) f a = ∑ i ∈ Finset.univ.filter (fun i => f i = a), xs[i.val] := by
    apply Finset.sum_congr rfl
    intro i _
    have row : [xs, xs][a.val] = xs := by fin_cases a <;> rfl
    change [xs, xs][a.val].getD i.val 0 = _
    rw [row]
    exact List.getD_eq_getElem xs 0 i.isLt
  have split (f : Fin xs.length → Fin 2) :
      (b * b ≤ ∏ a : Fin 2, utility (twoAgents b xs) f a) ↔
        ∑ i ∈ Finset.univ.filter (fun i => f i = 0), xs[i.val] = b := by
    erw [Fin.prod_univ_two, share, share]
    apply reaches_iff
    have h := Finset.sum_fiberwise Finset.univ f (fun i => xs[i.val])
    rwa [Fin.sum_univ_two, Fin.sum_univ_getElem, total] at h
  -- Positions distinguish equal weights, including repeated zeroes.
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) xs.get b
  rw [← List.ofFn_eq_map, List.ofFn_get] at sub
  rw [and_iff_right wf, sub]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, fun j _ => List.mem_finRange j, (split f).mp hf⟩
  · rintro ⟨S, -, hS⟩
    let f : Fin xs.length → Fin 2 := fun i => if i ∈ S then 0 else 1
    refine ⟨f, (split f).mpr ?_⟩
    have hf : Finset.univ.filter (fun i => f i = 0) = S := by ext i; simp [f]
    rw [hf]
    exact hS

-- The SUBSET-SUM encoding is the pair (target, weights). Only its first component
-- needs arithmetic; we count and copy the list without iterating up to its sum.
private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec maximumNashSocialWelfareDec := by
  have target : PolyRaw (fun p : ℕ × List ℕ => p.1) := PolyRaw.fst
  have weights : PolyRaw (fun p : ℕ × List ℕ => p.2) := PolyRaw.snd
  have mul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := BinaryNatArith.natMul_raw
  have poly : PolyRaw (fun p : ℕ × List ℕ => twoAgents p.1 p.2) :=
    (weights.comp PolyRaw.length).pair
      ((weights.cons weights.singleton).pair ((target.pair target).comp mul))
  obtain ⟨g, hg, spec⟩ := poly
  have encode (xs : List ℕ) (b : ℕ) : g (encodeSS xs b) = bitEncode (twoAgents b xs) := by
    rw [← SSVerify.bitEncode_cons_eq_encodeSS]
    exact spec (b, xs)
  refine ⟨_, MembershipMachine.isPolyTime_reduceToSubsetSum.comp hg, fun x => ?_⟩
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp [partitionDec, reduceToSubsetSum, hd, noSS, encode, maximumNashSocialWelfareDec,
      twoAgents, MaximumNashSocialWelfareFeasible, utility]
  | some xs =>
    have total : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right xs id 2
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, partitionDec, reduceToSubsetSum, hd, encode,
      maximumNashSocialWelfareDec, bitDecode_bitEncode, decide_eq_true_eq, twoAgents_iff total,
      feasible_iff_doubled_sublist]

/-- **SAT reduces to MAXIMUM NASH SOCIAL WELFARE with additive valuations.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Ramezani and Endriss (2010) (problem); hardness from
PARTITION as in the module docstring. -/
public theorem satDec_polyManyOneRed_maximumNashSocialWelfare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumNashSocialWelfareDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_reduction

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
