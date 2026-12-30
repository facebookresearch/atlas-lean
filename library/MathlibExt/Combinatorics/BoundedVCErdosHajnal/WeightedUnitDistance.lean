/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.UnitDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted unit-distance edges

Give each edge the lesser of its two endpoint weights. The unit-distance bound still holds,
with total weight in place of the number of vertices, by counting at each integer threshold.
-/

namespace MathlibExt.Combinatorics.UnitDistance

open Finset

variable {V : Type*} [DecidableEq V]

private theorem bases_filter (F : Finset (Finset V)) (a : V) (p : Finset V → Prop)
    [DecidablePred p] :
    bases a (F.filter p) = (bases a F).filter fun s => p s ∧ p (insert a s) := by
  ext s
  simp [bases]
  tauto

private theorem sum_counts {ι : Type*} (A : Finset ι) (w : ι → ℕ) {M : ℕ}
    (h : ∀ s ∈ A, w s ≤ M) : ∑ k ∈ range M, (A.filter fun s => k < w s).card = ∑ s ∈ A, w s := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_boole]
  have e : ((range M).filter fun k => k < w s) = range (w s) := by
    ext k
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun hk => hk.trans_le (h s hs)
  simp [e]

/-- For a finite set family on a finite ground type with natural-number weights, the sum over
unit-distance edges of the minimum endpoint weight is at most the VC-dimension times the sum
of the vertex weights. -/
public theorem sum_min_weight_le [Fintype V] (F : Finset (Finset V)) (w : Finset V → ℕ) :
    ∑ a, ∑ s ∈ bases a F, min (w s) (w (insert a s)) ≤ F.vcDim * ∑ s ∈ F, w s := by
  let M := F.sup w
  have hw (s) (hs : s ∈ F) : w s ≤ M := le_sup (f := w) hs
  let level (k : ℕ) := F.filter fun s => k < w s
  have count (a : V) : ∑ k ∈ range M, (bases a (level k)).card =
      ∑ s ∈ bases a F, min (w s) (w (insert a s)) := by
    simpa only [level, bases_filter, lt_min_iff] using
      sum_counts (bases a F) (fun s => min (w s) (w (insert a s)))
        (fun s hs => (min_le_left ..).trans
          (hw s (mem_nonMemberSubfamily.mp (mem_inter.mp hs).1).1))
  simp_rw [← count]
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ range M, F.vcDim * (level k).card := sum_le_sum fun k _ =>
      (sum_card_bases_le (level k)).trans (Nat.mul_le_mul_right _ (vcDim_mono (filter_subset ..)))
    _ = _ := by rw [← mul_sum, sum_counts F w hw]

end MathlibExt.Combinatorics.UnitDistance
