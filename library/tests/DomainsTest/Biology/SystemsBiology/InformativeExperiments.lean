/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.InformativeExperiments

/-! # Tests for distinguishing regulatory programs by experiments

Two programs with opposite responses in the single model state of a single experiment: the
experiment distinguishes them, robustness applies, and the one-step list is a greedy run.
-/

public section

namespace DomainsTest.Biology.SystemsBiology.InformativeExperiments

open Domains.Biology.SystemsBiology.InformativeExperiments

/-- Two programs, one experiment with one predicted model state, and opposite responses. -/
def D : Design (Fin 2) Unit Unit Bool where
  predicted _ _ := True
  resp ρ _ := decide (ρ = 0)

/-- The experiment separates the two programs. -/
theorem partition_not : ¬ D.partition () 0 1 := by
  rw [D.partition_eq_iSup ⟨(), trivial⟩]
  have : (⨆ m, ⨆ (_ : D.predicted () m), Setoid.ker (D.resp · m)) =
      Setoid.ker (D.resp · ()) := by
    simp only [D, iSup_unique]
  rw [this, Setoid.ker_def]
  simp [D]

/-- The one-experiment list distinguishes the two programs. -/
theorem distinguishes : D.Distinguishes [()] 0 1 := D.distinguishes_iff.2 fun h =>
  partition_not ((D.listPartition_apply).1 h () (List.mem_singleton_self _))

/-- Robustness: under the predicted model state, the responses differ. -/
example : ∃ e ∈ [()], D.resp 0 ((fun _ => ()) e) ≠ D.resp 1 ((fun _ => ()) e) :=
  D.distinguishes_robust distinguishes (fun _ => ()) fun _ _ => trivial

/-- The one-experiment list is a greedy run over the single candidate. -/
example : D.IsGreedyRun {()} [()] := by
  refine D.isGreedyRun_iff.2 ⟨fun e _ => Finset.mem_singleton.2 rfl, ?_, fun k hk => ?_⟩
  · ext ρ ρ'
    simp only [D.listPartition_apply, Finset.mem_toList, Finset.mem_singleton, List.mem_singleton]
  · have hk0 : k = 0 := by simpa using hk
    subst hk0
    refine ⟨fun h => ?_, fun e he => ?_⟩
    · have h0 : D.listPartition (List.take 0 [()]) 0 1 :=
        (D.listPartition_apply (E := List.take 0 [()]) (ρ := 0) (ρ' := 1)).2 (by simp)
      rw [h] at h0
      exact partition_not
        ((D.listPartition_apply (E := ({()} : Finset Unit).toList)).1 h0 () (by simp))
    · rw [Finset.mem_singleton.1 he]
      simp

end DomainsTest.Biology.SystemsBiology.InformativeExperiments
