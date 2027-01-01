/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.CompletionRing
public import Mathlib.Topology.Order.OrderClosed

/-!
# Mass and order on the completed ring

On the completed Boolean algebra the norm is monotone and subadditive on finite joins, and the
order has a closed graph. The distance between any two elements is the norm of their symmetric
difference; for `a ≤ b` it equals the norm of `b \ a`.

## References

* [M. Talagrand, *Maharam's problem* (§7, metric completion)][talagrand2006maharam]
-/

@[expose] public section

open UniformSpace
open scoped symmDiff

namespace MathlibExt.MeasureTheory.Talagrand

/-- Multiplication in the completion still decreases the norm of the second factor. -/
theorem completed_mul_le (a b : Completed) : ‖a * b‖ ≤ ‖b‖ := by
  refine Completion.induction_on₂ a b
    (isClosed_le (continuous_fst.mul continuous_snd).norm continuous_snd.norm) ?_
  intro x y
  rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe]
  exact norm_mul_le_snd x y

/-- The norm respects the Boolean order on the completion. -/
theorem completed_norm_mono : Monotone (fun a : Completed ↦ ‖a‖) := by
  intro a b h
  have he : a * b = a := inf_eq_left.mpr h
  exact he ▸ completed_mul_le a b

/-- Symmetric difference in the completed Boolean algebra is ring addition. -/
theorem completed_symmDiff (a b : Completed) : a ∆ b = a + b :=
  ofBoolAlg_symmDiff (toBoolAlg a) (toBoolAlg b)

/-- The completed distance is the norm of the symmetric difference. -/
theorem completed_dist (a b : Completed) : dist a b = ‖a ∆ b‖ := by
  rw [dist_eq_norm, BooleanRing.sub_eq_add, completed_symmDiff]

/-- For comparable elements their distance is the norm of the larger element minus the smaller one
in the Boolean algebra. -/
theorem completed_dist_of_le {a b : Completed} (h : a ≤ b) : dist b a = ‖b \ a‖ := by
  rw [completed_dist, symmDiff_of_ge h]

/-- The completed norm is subadditive on joins. -/
theorem completed_norm_sup (a b : Completed) : ‖a ⊔ b‖ ≤ ‖a‖ + ‖b‖ := by
  have he : a ⊔ b = a + (b \ a) := (symmDiff_sdiff_eq_sup a b).symm.trans (completed_symmDiff _ _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (completed_norm_mono sdiff_le))

/-- The norm of a finite join is bounded by the sum of the norms. -/
theorem completed_norm_finset_sup {ι : Type*} (S : Finset ι) (a : ι → Completed) :
    ‖S.sup a‖ ≤ ∑ i ∈ S, ‖a i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => change ‖(0 : Completed)‖ ≤ 0; simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (completed_norm_sup _ _).trans (add_le_add le_rfl ih)

/-- The order is closed: its graph is the equality locus of multiplication and first projection.
-/
instance instCompletedOrderClosed : OrderClosedTopology Completed where
  isClosed_le' := by
    have h : IsClosed {p : Completed × Completed | p.1 * p.2 = p.1} :=
      isClosed_eq (continuous_fst.mul continuous_snd) continuous_fst
    simpa only [show (fun p : Completed × Completed ↦ p.1 * p.2 = p.1) =
      (fun p ↦ p.1 ≤ p.2) from funext fun p ↦ propext (inf_eq_left (a := p.1) (b := p.2))] using h

end MathlibExt.MeasureTheory.Talagrand
