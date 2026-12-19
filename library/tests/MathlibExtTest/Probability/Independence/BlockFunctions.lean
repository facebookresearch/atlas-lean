/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Independence.BlockFunctions
import MathlibExt.Probability.Distributions.ExponentialMaximum
import Mathlib.Probability.Distributions.Bernoulli

/-! # Three disjoint blocks of fair coins -/

open MeasureTheory ProbabilityTheory Set

private abbrev Coord := (i : Fin 3) × Fin (i.val + 1)

private noncomputable abbrev fair : Measure ℝ :=
  bernoulliMeasure 0 1 ⟨1 / 2, by constructor <;> norm_num⟩

local notation "P" => Measure.pi (fun _ : Coord ↦ fair)

-- In blocks of sizes one, two and three, the chance that all three contain a head is
-- (1/2)(3/4)(7/8). This uses a three-way intersection, not just pairwise independence.
example : (P).real {ω | ∀ i : Fin 3, 0 < ⨆ j : Fin (i.val + 1), ω ⟨i, j⟩} = 21 / 64 := by
  let X (i : Fin 3) (j : Fin (i.val + 1)) (ω : Coord → ℝ) := ω ⟨i, j⟩
  let M (i : Fin 3) (ω : Coord → ℝ) := ⨆ j, X i j ω
  have hi : iIndepFun (fun p : Coord ↦ X p.1 p.2) P :=
    iIndepFun_pi (X := fun (_ : Coord) (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hm : iIndepFun M P := iIndepFun_block_functions (X := X)
    (fun i j ↦ measurable_pi_apply (⟨i, j⟩ : Coord)) hi
    (fun _ v ↦ ⨆ j, v j) (fun _ ↦ Measurable.iSup measurable_pi_apply)
  have hc (i : Fin 3) (j : Fin (i.val + 1)) : (P).real {ω | X i j ω ≤ 0} = 1 / 2 := by
    have h := (measurePreserving_eval (fun _ : Coord ↦ fair) ⟨i, j⟩).measureReal_preimage
      (measurableSet_Iic (a := (0 : ℝ))).nullMeasurableSet
    exact h.trans (bernoulliMeasure_real_apply_of_mem_of_notMem _ measurableSet_Iic le_rfl
      (by norm_num))
  have hb (i : Fin 3) : (P).real {ω | 0 < M i ω} = 1 - (1 / 2) ^ (i.val + 1) := by
    have hcomp : {ω | 0 < M i ω} = {ω | M i ω ≤ 0}ᶜ := by ext ω; simp
    rw [hcomp, measureReal_compl (measurableSet_le (Measurable.iSup (fun j ↦
      measurable_pi_apply (⟨i, j⟩ : Coord))) measurable_const), probReal_univ]
    change 1 - (P).real {ω | (⨆ j, X i j ω) ≤ 0} = _
    rw [(hi.precomp (sigma_mk_injective (i := i))).measureReal_iSup_le]
    simp_rw [hc]; simp
  change (P).real {ω | ∀ i, 0 < M i ω} = _
  rw [show {ω | ∀ i, 0 < M i ω} = ⋂ i, {ω | 0 < M i ω} by ext; simp, measureReal_def,
    hm.meas_iInter (s := fun i ↦ {ω | 0 < M i ω}) (fun i ↦ ⟨Ioi 0, measurableSet_Ioi, rfl⟩),
    ENNReal.toReal_prod]
  change ∏ i, (P).real {ω | 0 < M i ω} = _
  simp_rw [hb]
  norm_num [Fin.prod_univ_succ]
