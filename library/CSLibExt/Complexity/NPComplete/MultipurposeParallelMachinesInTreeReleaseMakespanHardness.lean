/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespanDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to unit-time in-tree scheduling on multipurpose parallel machines

The flow-shop reduction uses just one stage. Its machine list becomes each job's eligibility
list, and the start and machine of the sole operation give the schedule of that job.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open MultipurposeFlowShopInTreeReleaseMakespan (MultipurposeFlowShopInTreeReleaseMakespanInstance
  MultipurposeFlowShopInTreeReleaseMakespanFeasible multipurposeFlowShopInTreeReleaseMakespanDec
  exists_singleStage_reduction)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)

-- Copy the explicitly listed machines, not a range formed from a binary machine count.
private def toParallel (i : MultipurposeFlowShopInTreeReleaseMakespanInstance) :
    MultipurposeParallelMachinesInTreeReleaseMakespanInstance :=
  (((List.replicate i.2.2.1.length 1, i.1, i.2.2.2), i.2.2.1),
    List.replicate i.2.2.1.length i.2.1.flatten)

private theorem poly_toParallel : PolyRaw toParallel := by
  have hr : PolyRaw (fun i : MultipurposeFlowShopInTreeReleaseMakespanInstance => i.2.2.1) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hm : PolyRaw (fun i : MultipurposeFlowShopInTreeReleaseMakespanInstance => i.2.1.flatten) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.flatten
  have hu := hr.listMap (f := fun _ _ => (1 : ℕ)) (PolyRaw.const 1)
  have he := hr.listMap (f := fun i _ => i.2.1.flatten) (PolyRaw.fst.comp hm)
  simp only [List.map_const'] at hu he
  exact ((hu.pair (PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd))).pair
    hr).pair he

variable {m : ℕ} {r : List ℕ} {p : List (ℕ × ℕ)} {k : ℕ}

private theorem wellFormed_toParallel
    (h : MultipurposeFlowShopInTreeReleaseMakespan.WellFormed (m, [List.range m], r, p, k))
    (hk : 0 < k) : WellFormed (toParallel (m, [List.range m], r, p, k)) := by
  obtain ⟨-, hne, ⟨hp, ho⟩, ht⟩ := h
  have hm := List.range_ne_nil.mp (hne (List.range m) List.mem_cons_self)
  simp only [toParallel, WellFormed, ParallelMachinesInTreeReleaseMakespan.WellFormed,
    PrecedenceConstrainedScheduling.WellFormed, PrecedenceConstrainedScheduling.Task,
    PrecedenceConstrainedSchedulingOpposingForests.ImmediatePredecessor,
    PrecedenceConstrainedScheduling.Prec, List.length_replicate, List.flatten_singleton]
  refine ⟨⟨⟨?_, Nat.pos_of_ne_zero hm, hp, ?_, hk⟩, trivial, ?_⟩, trivial, ?_⟩
  · exact fun _ h => (List.mem_replicate.mp h).2
  · change IsStrictOrder (Fin (List.replicate r.length (1 : ℕ)).length)
      (MultipurposeFlowShopPrecedenceMakespan.Prec p)
    rw [List.length_replicate]
    exact ho
  · rw [List.length_replicate]
    exact ht
  · intro μ hμ
    rw [(List.mem_replicate.mp hμ).2]
    exact ⟨List.range_ne_nil.mpr hm, fun _ h => List.mem_range.mp h⟩

private theorem feasible_iff :
    MultipurposeFlowShopInTreeReleaseMakespanFeasible (m, [List.range m], r, p, k) ↔
      MultipurposeParallelMachinesInTreeReleaseMakespanFeasible
        (toParallel (m, [List.range m], r, p, k)) := by
  simp only [MultipurposeParallelMachinesInTreeReleaseMakespanFeasible, toParallel,
    PrecedenceConstrainedScheduling.Task, PrecedenceConstrainedScheduling.taskLength,
    PrecedenceConstrainedScheduling.Prec, ParallelMachinesInTreeReleaseMakespan.releaseDate,
    eligible, List.get_eq_getElem, List.getElem_replicate, List.flatten_singleton]
  rw [List.length_replicate]
  have date (i : Fin r.length) : r.getD i 0 = r.get i := List.getD_eq_get _ _ i
  have machines (i : Fin r.length) :
      (List.replicate r.length (List.range m)).getD i [] = List.range m :=
    List.getD_replicate _ i.isLt
  simp only [date, machines, List.mem_range]
  constructor
  · rintro ⟨σ, a, ⟨⟨-, -, disj⟩, prec⟩, rel, finish⟩
    have endTime (i : Fin r.length) : σ i 0 + 1 ≤ completionTime (fun _ _ => 1) σ i :=
      Finset.le_sup (f := fun s => σ i s + 1) (Finset.mem_univ _)
    refine ⟨fun i => σ i 0, fun i => a i 0, fun i => (a i 0).isLt, ?_, fun i => rel i 0,
      fun i j h => (endTime i).trans (prec i j h 0), fun i => (endTime i).trans (finish i)⟩
    intro i j hij he
    have h := disj i 0 j 0 (by simp [hij]) (Fin.ext he)
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
    exact Nat.lt_or_gt_of_ne h
  · rintro ⟨σ, a, ha, sep, rel, prec, finish⟩
    refine ⟨fun i _ => σ i, fun i _ => ⟨a i, ha i⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun i _ => rel i,
      fun i => Finset.sup_le fun _ _ => finish i⟩
    · intro i s
      obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact List.mem_range.mpr (ha i)
    · intro i s hs; simp at hs
    · intro i s j t hne he
      have hij : i ≠ j := fun h => hne (Prod.ext h (Subsingleton.elim (α := Fin 1) _ _))
      have h := sep i j hij (congrArg Fin.val he)
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
      change σ i ≠ σ j
      omega
    · exact fun i j h _ => Finset.sup_le fun _ _ => prec i j h

/-- **SAT reduces to MPM PARALLEL MACHINES `PMPM|intree; p_i = 1; r_i|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Garey and Johnson (1977); Brucker and Knust,
*Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeParallelMachinesInTreeReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelMachinesInTreeReleaseMakespanDec := by
  obtain ⟨f, hf, shape, correct⟩ := exists_singleStage_reduction
  obtain ⟨g, hg, encode⟩ := poly_toParallel
  refine ⟨_, hf.comp hg, fun x => ?_⟩
  rw [correct, Function.comp_apply, encode]
  obtain ⟨hw, hs, hk⟩ := shape x
  generalize f x = i at *
  obtain ⟨m, μ, r, p, k⟩ := i
  change μ = [List.range m] at hs
  subst μ
  rw [Bool.eq_iff_iff]
  simp only [multipurposeFlowShopInTreeReleaseMakespanDec,
    multipurposeParallelMachinesInTreeReleaseMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, wellFormed_toParallel hw hk, true_and, feasible_iff]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesInTreeReleaseMakespan
