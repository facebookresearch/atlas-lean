/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionDefs

import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion.Internal.PolyTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to the three-machine unit no-wait open shop with chains

The objective is the sum of the weighted completion times of the jobs. The reduction preserves
acceptance on every bit string, including malformed encodings.

The strong NP-hardness of this problem is recorded in P. Brucker and S. Knust, *Complexity
results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (class
`o_now`, entry `O3|p_ij=1;chains;no-wait|Σw_iC_i`), citing V. G. Timkovsky, "Identical parallel
machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European
Journal of Operational Research 149 (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1. This
formalisation makes no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion

open F3UnitChainsWeightedCompletion (F3UnitChainsWeightedCompletionInstance WellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)
open O3UnitChainsWeightedCompletion (O3UnitChainsWeightedCompletionFeasible
  o3UnitChainsWeightedCompletionDec)
open O3UnitChainsWeightedCompletion.Internal
open Finset

/- A no-wait schedule is an open-shop schedule in which job `j` completes by `S j + 3`. -/
private theorem feasible_of_noWait {i : F3UnitChainsWeightedCompletionInstance}
    (h : O3UnitChainsNoWaitWeightedCompletionFeasible i) :
    O3UnitChainsWeightedCompletionFeasible i := by
  obtain ⟨S, σ, ⟨hs, hS⟩, hcost⟩ := h
  refine ⟨σ, hs, le_trans (sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) hcost⟩
  exact Finset.sup_le fun k _ => (hS k j).2

/- With no jobs, the no-wait problem is feasible for every bound. -/
private theorem noWait_of_length_eq_zero {i : F3UnitChainsWeightedCompletionInstance}
    (h0 : i.1.length = 0) : O3UnitChainsNoWaitWeightedCompletionFeasible i := by
  have hj (j : Fin i.1.length) : False := by have := j.isLt; omega
  refine ⟨fun _ => 0, fun _ _ => 0, ⟨⟨fun _ a => (hj a).elim, fun j => (hj j).elim,
    fun a => (hj a).elim⟩, fun _ j => (hj j).elim⟩, ?_⟩
  rw [sum_eq_zero fun j _ => (hj j).elim]
  exact Nat.zero_le _

/- On the heavy instances, a feasible open-shop schedule gives blocks and lanes, and job `j` of
block `b j` then runs without waiting from time `3 b j` on. -/
private theorem noWait_of_heavy (g : Windows.Data) (xs : List Windows.Cell)
    (hn : xs.length = 3 * g.H)
    (h : O3UnitChainsWeightedCompletionFeasible
      (xs.map fun x => g.W + Windows.extra x, Windows.edges xs,
        g.W * Windows.minimum g.H + g.budget)) :
    O3UnitChainsNoWaitWeightedCompletionFeasible
      (xs.map fun x => g.W + Windows.extra x, Windows.edges xs,
        g.W * Windows.minimum g.H + g.budget) := by
  have hlen : (xs.map fun x => g.W + Windows.extra x).length = 3 * g.H := by simpa using hn
  have hu (j) : (xs.map fun x => g.W + Windows.extra x).get j =
      g.W + ((xs.map fun x => g.W + Windows.extra x).get j - g.W) := by
    simp only [List.get_eq_getElem, List.getElem_map]; omega
  obtain ⟨b, l, hb, hinj, harc, hcost⟩ :=
    (Windows.heavy hlen (A := Windows.edges xs) _ _ hu (Nat.lt_succ_self _)).mp h
  refine ⟨fun j => 3 * b j, Tight.ofBlocks b l,
    ⟨Tight.ofBlocks_schedule hinj harc, fun k j => ?_⟩, ?_⟩
  · have := Nat.mod_lt ((k : ℕ) + l j) (show 0 < 3 by omega)
    simp only [Tight.ofBlocks]
    omega
  · have key (j) : (xs.map fun x => g.W + Windows.extra x).get j * (3 * b j + 3) =
        g.W * (3 * b j + 3) +
          ((xs.map fun x => g.W + Windows.extra x).get j - g.W) * (3 * b j + 3) := by
      rw [← add_mul, ← hu j]
    rw [sum_congr rfl fun j _ => key j, sum_add_distrib, ← mul_sum, Windows.tightSum hlen hb hinj]
    exact Nat.add_le_add_left hcost _

/- The two problems agree on every instance that the open-shop reduction outputs. -/
private theorem feasible_iff (g : Windows.Data) (xs : List Windows.Cell) :
    O3UnitChainsNoWaitWeightedCompletionFeasible (Windows.chooseShop g xs) ↔
      O3UnitChainsWeightedCompletionFeasible (Windows.chooseShop g xs) := by
  refine ⟨feasible_of_noWait, fun h => ?_⟩
  unfold Windows.chooseShop at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · exact noWait_of_length_eq_zero rfl
  · exact noWait_of_heavy g xs h3 h
  · exact noWait_of_length_eq_zero rfl
  · exact noWait_of_length_eq_zero rfl

/- Hence the two decision problems agree on the encoding of every such instance. -/
private theorem dec_chooseShop (g : Windows.Data) (xs : List Windows.Cell) :
    o3UnitChainsNoWaitWeightedCompletionDec
        (MetaMathlibExt.BitstringEncoding.bitEncode (Windows.chooseShop g xs)) =
      o3UnitChainsWeightedCompletionDec
        (MetaMathlibExt.BitstringEncoding.bitEncode (Windows.chooseShop g xs)) := by
  simp only [o3UnitChainsNoWaitWeightedCompletionDec, o3UnitChainsWeightedCompletionDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  exact decide_eq_decide.mpr (and_congr_right fun _ => feasible_iff g xs)

/-- **SAT reduces to NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|Σw_iC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003); membership in NP is the certificate argument in
`O3UnitChainsNoWaitLateJobsWanted`. -/
public theorem satDec_polyManyOneRed_o3UnitChainsNoWaitWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsNoWaitWeightedCompletionDec := by
  obtain ⟨F, hF, hred⟩ := Windows.reduction
  refine ⟨F, hF, fun x => ?_⟩
  obtain ⟨hx, g, xs, he⟩ := hred x
  rw [hx, he, dec_chooseShop]

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion
