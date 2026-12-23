/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Numerical3DMDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.BigOperators.Group.List
import MathlibExt.Combinatorics.Enumerative.PermutationOneLineNotation
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to NUMERICAL 3-DIMENSIONAL MATCHING

`satDec_polyManyOneRed_numerical3DM` uses NUMERICAL MATCHING WITH TARGET SUMS. If the
individual targets sum to `s`, replacing each target `t` by `s - t` turns the desired
pair sum `t` into the common triple sum `s`. Putting these complements first keeps the
same two permutations of the other lists, even when some entries coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt.BitstringEncoding
open NumericalMatchingWithTargetSums (NumericalMatchingWithTargetSumsInstance
  NumericalMatchingWithTargetSumsFeasible numericalMatchingWithTargetSumsDec
  numericalMatchingWithTargetSums_npComplete)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private theorem exists_perm_range (n : ℕ) (P : List ℕ → Prop) :
    (∃ p, List.Perm p (List.range n) ∧ P p) ↔
      ∃ σ : Equiv.Perm (Fin n), P ((List.ofFn σ).map Fin.val) := by
  have hr : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hr]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨l, rfl, hl⟩ := (congrFun (congrFun (List.eq_map_comp_perm Fin.val) p)
      (List.finRange n)).mpr hp
    exact ⟨permOfList l hl, by rwa [ofFn_permOfList]⟩
  · rintro ⟨σ, h⟩
    exact ⟨_, (ofFn_perm_finRange σ).map Fin.val, h⟩

private theorem feasible_iff (x y t : List ℕ) (ht : t.length = x.length) :
    Numerical3DMFeasible (t.map (t.sum - ·), x, y, t.sum) ↔
      NumericalMatchingWithTargetSumsFeasible (x, y, t) := by
  simp only [Numerical3DMFeasible, NumericalMatchingWithTargetSumsFeasible, List.length_map,
    ht, exists_perm_range]
  refine exists_congr fun σ => exists_congr fun τ => ?_
  rw [Fin.forall_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hjt : j < t.length := ht.symm ▸ hj
  have hle := List.le_sum_of_mem (List.getElem_mem hjt)
  have get (π : Equiv.Perm (Fin x.length)) :
      ((List.ofFn π).map Fin.val).getD j 0 = π ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_ofFn]
  rw [get σ, get τ, List.getD_eq_getElem _ _ (by simpa using hjt), List.getElem_map,
    List.getD_eq_getElem t 0 hjt]
  omega

private def noInstance : Numerical3DMInstance := ([], [0], [], 0)

-- The output lengths already enforce the input length checks. Only the source requires
-- positivity, so test it before introducing complements, which may be zero.
private def reduce (i : NumericalMatchingWithTargetSumsInstance) : Numerical3DMInstance :=
  if (i.1 ++ i.2.1 ++ i.2.2).all (fun a => decide (0 < a)) then
    (i.2.2.map (i.2.2.sum - ·), i.1, i.2.1, i.2.2.sum)
  else noInstance

private theorem reduce_correct (i : NumericalMatchingWithTargetSumsInstance) :
    (NumericalMatchingWithTargetSums.WellFormed i ∧ NumericalMatchingWithTargetSumsFeasible i) ↔
      WellFormed (reduce i) ∧ Numerical3DMFeasible (reduce i) := by
  obtain ⟨x, y, t⟩ := i
  simp only [reduce, List.all_append, Bool.and_assoc, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, NumericalMatchingWithTargetSums.WellFormed]
  split
  · rename_i hp
    rw [eq_true hp]
    by_cases ht : t.length = x.length
    · simp [WellFormed, ht, feasible_iff x y t ht]
    · simp [WellFormed, ht, Ne.symm ht]
  · rename_i hp
    rw [eq_false hp]
    simp [noInstance, WellFormed]

private theorem polyPositive : PolyRaw (fun l : List ℕ => l.all fun a => decide (0 < a)) := by
  have step : PolyRaw (fun p : Bool × ℕ => p.1 && decide (0 < p.2)) :=
    PolyRaw.boolOp Bool.and PolyRaw.fst (((PolyRaw.const 0).pair PolyRaw.snd).comp PolyRaw.natLt)
  have fold := PolyRaw.foldl step 1 (by intro b l; simp [PolyRaw.encode_bool])
  refine (((PolyRaw.const true).pair PolyRaw.id).comp fold).congr fun l => ?_
  suffices ∀ b : Bool, l.foldl (fun b a => b && decide (0 < a)) b =
      (b && l.all fun a => decide (0 < a)) by simpa using this true
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Bool.and_assoc]

private theorem polyReduce : PolyRaw reduce := by
  -- The PARTITION reduction writes the sum as the first frame of its SUBSET-SUM output.
  have sum : PolyRaw (fun l : List ℕ => l.sum) := by
    refine ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
      fun l => ?_⟩
    simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]
  have hx : PolyRaw (fun i : NumericalMatchingWithTargetSumsInstance => i.1) := PolyRaw.fst
  have hy : PolyRaw (fun i : NumericalMatchingWithTargetSumsInstance => i.2.1) := PolyRaw.snd_fst
  have ht : PolyRaw (fun i : NumericalMatchingWithTargetSumsInstance => i.2.2) := PolyRaw.snd_snd
  have hs := ht.comp sum
  exact PolyRaw.ite (((hx.append hy).append ht).comp polyPositive)
    ((PolyRaw.listMap (f := fun i a => i.2.2.sum - a) ht
      ((PolyRaw.fst.comp hs).natSub PolyRaw.snd)).pair (hx.pair (hy.pair hs)))
    (PolyRaw.const noInstance)

/-- **SAT reduces to NUMERICAL 3-DIMENSIONAL MATCHING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), NUMERICAL 3-DIMENSIONAL MATCHING (strongly NP-complete). -/
public theorem satDec_polyManyOneRed_numerical3DM :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec numerical3DMDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (numericalMatchingWithTargetSums_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP) ?_
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine ⟨_, (PolyRaw.decodeElim (polyCanonical_prod hc (polyCanonical_prod hc hc))
    (polyDecodable_prod hd (polyDecodable_prod hd hd)) polyReduce noInstance).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases h : bitDecode (α := NumericalMatchingWithTargetSumsInstance) x with
  | none => simp [numericalMatchingWithTargetSumsDec, numerical3DMDec, h, noInstance, WellFormed]
  | some i =>
    simp only [numericalMatchingWithTargetSumsDec, numerical3DMDec, Function.comp_apply, h,
      Option.elim, bitDecode_bitEncode, decide_eq_decide]
    exact reduce_correct i

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
