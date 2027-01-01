/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.CompletedNorm
public import MathlibExt.MeasureTheory.ScottishBook163.DisjointApproximation
public import MathlibExt.MeasureTheory.ScottishBook163.MetricOrder

/-!
# Exhaustivity and order continuity on the completed algebra

The Hausdorff completion of the clopens for the mass distance is a complete Boolean algebra.
Its norm is a continuous submeasure: it tends to zero on every decreasing sequence with
infimum `⊥`. It also tends to zero on every pairwise disjoint sequence.

## References

* [M. Talagrand, *Maharam's problem* (§7, (7.2)–(7.3))][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter
open scoped symmDiff Topology

namespace MathlibExt.MeasureTheory.Talagrand

/-- Arbitrarily accurate approximation by disjoint clopens transfers exhaustivity to the
Hausdorff metric completion. -/
theorem completed_exhaustive (x : ℕ → Completed) (hd : Pairwise fun i j ↦ Disjoint (x i) (x j)) :
    Tendsto (fun i ↦ ‖x i‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le (half_pos hε)
  choose a ha using fun i ↦ exists_dist_lt (x i) (hδ i)
  have hlim := mass_exhaustive (disjointed a) (disjoint_disjointed a)
  refine (hlim.eventually_lt_const (half_pos hε)).mono fun n hn ↦ ?_
  have hle := BooleanSubmeasure.le_disjointed_sup_errors x (fun i ↦ intoCompletion (a i)) hd n
  rw [← BooleanSubmeasure.map_disjointed_nat intoCompletion a n] at hle
  have hb := (completed_norm_mono hle).trans (completed_norm_sup _ _)
  rw [norm_intoCompletion] at hb
  have herr : ‖(range (n + 1)).sup (fun i ↦ x i ∆ intoCompletion (a i))‖ ≤ ε / 2 := calc
    _ ≤ _ := completed_norm_finset_sup _ _
    _ ≤ ∑ i ∈ range (n + 1), δ i := sum_le_sum fun i _ ↦
      (completed_dist _ _ ▸ (ha i).le : ‖x i ∆ intoCompletion (a i)‖ ≤ δ i)
    _ ≤ _ := hsum _ (Set.subset_univ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith

/-- The completed algebra's order is complete, not just countably complete. -/
noncomputable instance instCompleteBACompleted : CompleteBooleanAlgebra Completed :=
  BooleanSubmeasure.completeOfMetricExhaustive (fun x ↦ ‖x‖) (fun _ hx ↦ norm_pos_iff.mpr hx)
    completed_exhaustive (fun _ _ h ↦ completed_dist_of_le h)

/-- The norm of a decreasing sequence with bottom infimum converges to zero. -/
theorem completed_continuous_bot (a : ℕ → Completed) (ha : Antitone a) (hinf : iInf a = ⊥) :
    Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) := by
  have hcomp (x y : Completed) : dist xᶜ yᶜ = dist x y := by
    rw [completed_dist, completed_dist x y, compl_symmDiff_compl]
  have hC := BooleanSubmeasure.cauchySeq_monotone_of_exhaustive (fun x : Completed ↦ ‖x‖)
    completed_exhaustive (fun _ _ h ↦ completed_dist_of_le h) (fun n ↦ (a n)ᶜ)
    (fun _ _ h ↦ compl_le_compl (ha h))
  have hCa : CauchySeq a := by simpa only [Metric.cauchySeq_iff, hcomp] using hC
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hCa
  have he := (isGLB_of_tendsto_atTop ha hb).unique (isGLB_iInf (f := a))
  rw [hinf] at he
  change b = 0 at he
  rw [he] at hb
  simpa only [norm_zero] using hb.norm

/-- The completed norm, packaged with the submeasure axioms and continuity from above. -/
noncomputable def completedSubmeasure : BooleanSubmeasure.ContinuousSubmeasure Completed where
  val := ⟨(‖·‖), completed_norm_mono⟩
  map_bot := by change ‖(0 : Completed)‖ = 0; exact norm_zero
  sup_le := completed_norm_sup
  continuous_bot := completed_continuous_bot

end MathlibExt.MeasureTheory.Talagrand
