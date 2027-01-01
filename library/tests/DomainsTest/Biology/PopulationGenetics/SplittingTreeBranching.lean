/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SplittingTreeBranching

/-! Tests for the branching property of splitting trees: the founders of the subtrees, the age of
the ancestor before and after its death, the births of an outcome with unit gaps, the law of one
subtree, and the existence of a regular outcome. -/

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeBranching

open MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.SplittingTree
open scoped ENNReal NNReal

/-- The subtree of the `(j + 1)`-th child of the ancestor is founded by that child. -/
example (ω : Sample) (j : ℕ) : subtree ω j [] = ω [j] := rfl

/-- The `(j + 1)`-th child of the `(i + 1)`-th child of the ancestor founds a subtree of the subtree
of its parent. -/
example (ω : Sample) (i j : ℕ) : subtree (subtree ω i) j [] = ω [j, i] := rfl

/-- An ancestor that never dies has age `1` at time `1`. -/
example : ageAt 1 ∞ = 1 := by simp [ageAt]

/-- An ancestor with lifetime `2` keeps the age `2` at time `3`. -/
example : ageAt 3 2 = 2 := by
  rw [ageAt, min_eq_right (by simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ 3 by norm_num))]
  rfl

/-- With unit gaps between its births, the ancestor bears `n` children by the age `n`. -/
example (n : ℕ) : birthCount (fun _ ↦ (∞, fun _ ↦ 1, fun _ ↦ 1)) [] n = n := by
  have hage : ∀ j, birthAge (fun _ ↦ (∞, fun _ ↦ 1, fun _ ↦ 1)) [] j = j + 1 := fun j ↦ by
    simp [birthAge, PoissonProcess.arrivalTime]
  refine eq_of_forall_lt_iff fun j ↦ ?_
  rw [lt_birthCount_iff (fun _ ↦ one_pos) (fun t ↦ ?_), hage]
  · rw [NNReal.coe_natCast]
    exact_mod_cast Nat.succ_le_iff
  · refine (Set.finite_Iic ⌈t⌉₊).subset fun k hk ↦ ?_
    have h1 : (k : ℝ) + 1 ≤ t := by simpa only [Set.mem_ofPred_eq, hage] using hk
    have h2 : (k : ℝ) ≤ ⌈t⌉₊ := by linarith [Nat.le_ceil t]
    exact_mod_cast h2

variable (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν)

/-- Each subtree of the ancestor has the law of the whole tree. -/
example (j : ℕ) : (measure PV hb hν).map (fun ω ↦ subtree ω j) = measure PV hb hν := by
  have h := congrArg (Measure.map ((fun q : ℕ → Sample ↦ q j) ∘ Prod.snd))
    (map_ancestor_subtree PV hb hν)
  rw [Measure.map_map ((measurable_pi_apply j).comp measurable_snd)
    ((measurable_pi_apply []).prodMk (measurable_pi_iff.2 measurable_subtree)),
    ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod] at h
  refine h.trans ?_
  simpa using Measure.infinitePi_map_eval (fun _ : ℕ ↦ measure PV hb hν) j

/-- A regular outcome exists. -/
example (hPV0 : PV {0} = 0) : ∃ ω, IsRegularTree ω :=
  (ae_isRegularTree PV one_pos one_pos hPV0).exists

end DomainsTest.Biology.PopulationGenetics.SplittingTreeBranching
