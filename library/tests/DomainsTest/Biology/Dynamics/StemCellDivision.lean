/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StemCellDivision

/-! Tests for `Domains.Biology.Dynamics.StemCellDivision` and its `Lineage` module.

* The canonical product space `ℕ × ℕ → ℝ × Fin 3`, whose coordinates are independent with law
  `Exp(2) ⊗ divisionLaw (1/2) (1/4)`, satisfies the hypotheses of
  `stem_cell_division_model_general_rates`. There, three founders have mean stem count
  `3 e^{t/2}` at time `t ≥ 0`, the stem count at time `0` is `3` with probability `1`, and the
  transition probability from `3` to `4` cells has derivative `2 · (1/2) · 3 = 3` at `t = 0`.
* The grafts of the two daughters of the root send `0` to `1` and `2`, and `1` to `3` and `5`,
  the first daughters of `1` and `2`.
* The `(d + 1)`-generation count of a tree whose root lives until time `5` is `1` at time `2`.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.LinearBirthDeath
open WantedExt.Biology.StemCellDivisionWanted

namespace DomainsTest.Biology.Dynamics.StemCellDivision

/-- The law of the canonical vertex data. -/
noncomputable abbrev canonicalLaw : Measure (ℕ × ℕ → ℝ × Fin 3) :=
  Measure.infinitePi fun _ ↦ (expMeasure 2).prod (divisionLaw (1 / 2) (1 / 4))

/-- The clauses of `stem_cell_division_model_general_rates` on the canonical product space with
`lam = 2`, `rPlus = 1/2`, `rMinus = 1/4` and three founders. -/
theorem canonical_clauses :
    have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    have := isProbabilityMeasure_divisionLaw (rPlus := 1 / 2) (rMinus := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)
    (∀ t, 0 ≤ t → ∀ k : ℕ, canonicalLaw.real {ω | stemCount (fun a ω ↦ ω a) 3 t ω = k} =
      transitionProb (1 / 2 * 2) (1 / 4 * 2) t 3 k) ∧
    (∀ t, 0 ≤ t → ∫ ω, (stemCount (fun a ω ↦ ω a) 3 t ω : ℝ) ∂canonicalLaw =
      3 * Real.exp (t / 2)) := by
  intro h1 h2
  obtain ⟨hlaw, -, -, hmean, -, -⟩ := stem_cell_division_model_general_rates canonicalLaw 2
    (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 3 (fun a ω ↦ ω a)
    (fun a ↦ measurable_pi_apply a)
    (fun a ↦ ⟨(measurable_pi_apply a).aemeasurable, Measure.infinitePi_map_eval _ a⟩)
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id)
  refine ⟨hlaw, fun t ht ↦ ?_⟩
  rw [(hmean t ht).2]
  congr 2
  ring

/-- On the canonical product space, three founders have mean stem count `3 e^{t/2}` at every time
`t ≥ 0`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    have := isProbabilityMeasure_divisionLaw (rPlus := 1 / 2) (rMinus := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)
    ∫ ω, (stemCount (fun a ω ↦ ω a) 3 t ω : ℝ) ∂canonicalLaw = 3 * Real.exp (t / 2) :=
  canonical_clauses.2 t ht

/-- On the canonical product space, the stem count of three founders at time `0` is `3` with
probability `1`. -/
example :
    have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
    have := isProbabilityMeasure_divisionLaw (rPlus := 1 / 2) (rMinus := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)
    canonicalLaw.real {ω | stemCount (fun a ω ↦ ω a) 3 0 ω = 3} = 1 := by
  intro h1 h2
  rw [canonical_clauses.1 0 le_rfl 3, transitionProb_zero_time]
  simp

/-- The generator clause at `n = 3`, `k = 4` for `lam = 2`, `rPlus = 1/2`, `rMinus = 1/4`: the
transition probability from `3` to `4` cells has derivative `3` at `t = 0`. -/
example : HasDerivAt (fun t ↦ transitionProb (1 / 2 * 2) (1 / 4 * 2) t 3 4) 3 0 := by
  have h := hasDerivAt_transitionProb_zero_time (b := 1 / 2 * 2) (d := 1 / 4 * 2)
    (by norm_num) (by norm_num) 3 4
  norm_num at h ⊢
  exact h

/-- The grafts of the two daughters of the root send the root of the subtree to the daughter
itself. -/
example : graft 1 0 = 1 ∧ graft 2 0 = 2 := ⟨graft_zero 1, graft_zero 2⟩

/-- The first daughter of the root of a daughter's subtree is that daughter's first daughter:
`graft 1 1 = 3 = 2 · 1 + 1` and `graft 2 1 = 5 = 2 · 2 + 1`. -/
example : graft 1 1 = 3 ∧ graft 2 1 = 5 := by
  have h : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  simp [graft, h]

/-- A root that lives until time `5` is the only stem cell of its tree at time `2`, whatever the
positive depth of the truncation; depth zero counts nothing. -/
example (d : ℕ) (ω : ℕ → ℝ × Fin 3) (h : ω 0 = (5, 2)) : treeCount (d + 1) 0 2 ω = 1 := by
  rw [treeCount_succ, h]
  norm_num

end DomainsTest.Biology.Dynamics.StemCellDivision
