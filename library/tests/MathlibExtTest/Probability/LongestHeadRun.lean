/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LongestHeadRun
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

open Finset ProbabilityTheory.HeadRuns

-- A run crossing the left endpoint is counted in full in the two-sided version.
example : longestHeadRun (fun i : ℤ ↦ {_ω : Unit | -1 ≤ i ∧ i ≤ 1}) 1 () = 3 := by
  apply le_antisymm
  · refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun k ↦ iSup_le fun hw ↦ ?_
    have hj' : j = 0 := by omega
    subst j
    apply ENat.natCast_le_natCast.mpr
    by_contra! hk
    simp only [Set.mem_iInter, mem_Ioc, Set.mem_ofPred_eq] at hw
    have := hw (-2) (by omega)
    omega
  · refine le_iSup_of_le 0 (le_iSup_of_le (by decide : 0 < 1)
      (le_iSup_of_le 3 (le_iSup_of_le ?_ le_rfl)))
    simp only [Set.mem_iInter, mem_Ioc, Set.mem_ofPred_eq]
    omega

-- In the one-sided version even an all-head sequence cannot start before the first flip.
example (n : ℕ) : longestHeadRunPrefix (fun _ ↦ (Set.univ : Set Unit)) n () = n := by
  let A (i : ℤ) : Set Unit := if 0 < i then Set.univ else ∅
  suffices longestHeadRun A n () = (n : ℕ∞) by
    change (longestHeadRun A n ()).toNat = n
    simp [this]
  apply le_antisymm
  · refine iSup_le fun j ↦ iSup_le fun hj ↦ iSup_le fun k ↦ iSup_le fun hw ↦ ?_
    apply ENat.natCast_le_natCast.mpr
    by_contra! hk
    simp only [Set.mem_iInter, mem_Ioc] at hw
    have hm := hw 0 (by omega)
    simp [A] at hm
  · cases n with
    | zero => simp
    | succ m =>
      refine le_iSup_of_le m (le_iSup_of_le (Nat.lt_succ_self m)
        (le_iSup_of_le (m + 1) (le_iSup_of_le ?_ le_rfl)))
      simp only [Set.mem_iInter, mem_Ioc, sub_self]
      intro i hi
      simp [A, hi.1]

open MeasureTheory ProbabilityTheory Filter Topology

-- The one-sided law specializes to the independent product of fair Boolean draws.
example : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)),
    Tendsto (fun n : ℕ ↦ longestHeadRunPrefix (fun i ↦ {x : ℕ → Bool | x i = true}) n ω /
      Real.logb 2 n) atTop (𝓝 1) := by
  let ν := uniformOn (Set.univ : Set Bool)
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let A (i : ℕ) : Set (ℕ → Bool) := (fun x ↦ x i) ⁻¹' {true}
  have hA (i : ℕ) : MeasurableSet (A i) := (measurable_pi_apply i) (measurableSet_singleton _)
  have hX : iIndepFun (fun (i : ℕ) (x : ℕ → Bool) ↦ x i) μ :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  apply ae_tendsto_longestHeadRunPrefix_div_logb (A := A) hA
  · apply (iIndepSet_iff_meas_biInter hA).mpr
    exact fun s ↦ hX.measure_inter_preimage_eq_mul s (sets := fun _ ↦ {true})
      (fun _ _ ↦ measurableSet_singleton _)
  · intro i
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).measureReal_preimage
      (measurableSet_singleton true).nullMeasurableSet
    rw [show μ.real (A i) = ν.real {true} from h, measureReal_def, uniformOn_univ]
    norm_num [ENNReal.toReal_div]
