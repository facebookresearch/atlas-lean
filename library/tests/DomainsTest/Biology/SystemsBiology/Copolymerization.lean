/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.Copolymerization
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum

/-! # Matching the tip, all three recurrence regimes, and the units of speed -/

open Copolymerization MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section
namespace CopolymerizationTest

-- The leftmost letter is the active one. A removal aimed at the buried letter does nothing.
example : step ([0, 1] : List (Fin 2)) (.inr 1) = [0, 1] := by decide
example : step ([0, 1] : List (Fin 2)) (.inr 0) = [1] := by decide
example : step ([0, 1] : List (Fin 2)) (.inl 1) = [1, 0, 1] := by decide

local instance expFour : IsProbabilityMeasure (expMeasure 4) :=
  isProbabilityMeasure_expMeasure (by norm_num)

local notation "P" => Measure.infinitePi (fun _ : ℕ => expMeasure 4)

private theorem raw (n : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω n) (expMeasure 4) P :=
  ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩

private theorem positive : ∀ᵐ ω ∂P, ∀ n, 0 < ω n :=
  PoissonProcess.ae_interarrival_pos (r := 4) (by norm_num) (by simpa using raw)

private theorem clipped (n : ℕ) : HasLaw (fun ω : ℕ → ℝ => max (ω n) 0) (expMeasure 4) P :=
  (raw n).congr (positive.mono fun _ h => max_eq_left (h n).le)

private def clock : RenewalProcess P where
  gap n ω := max (ω n) 0
  measurable_gap n := (measurable_pi_apply n).max measurable_const
  gap_nonneg _ _ := le_max_right _ _
  indep_gap := iIndepFun_infinitePi (X := fun _ (x : ℝ) => max x 0)
    (fun _ => measurable_id.max measurable_const)
  identDistrib_gap n := (clipped n).identDistrib (clipped 0)
  measure_gap_pos := by
    have h : {ω : ℕ → ℝ | 0 < max (ω 0) 0} ∈ ae P :=
      positive.mono fun _ h => (h 0).trans_le (le_max_left _ _)
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const
      ((measurable_pi_apply _).max measurable_const))).mp h]
    exact one_pos

private def below : Rates 0 := ⟨fun _ => 1, fun _ => 3, by intro; norm_num, by intro; norm_num⟩
private def critical : Rates 0 := ⟨fun _ => 2, fun _ => 2, by intro; norm_num, by intro; norm_num⟩
private def above : Rates 0 := ⟨fun _ => 3, fun _ => 1, by intro; norm_num, by intro; norm_num⟩

private theorem law4 (r : Rates 0) (hr : r.rate = 4) :
    HasLaw (clock.gap 0) (expMeasure r.rate) P := by
  rw [hr]; exact clipped 0

example : below.meanExcursion clock 0 < ⊤ := by
  have h := below.recurrence clock (law4 below (by norm_num [Rates.rate, below]))
  exact (h.2.2.1 (by norm_num [below]) 0).2

-- Almost sure return still holds even though the excursion has infinite mean.
example : (critical.law.prod P).real {y | ∀ t : ℝ≥0,
    Rates.polymer clock ([0] : List (Fin 1)) t y ≠ []} = 0 ∧
    critical.meanExcursion clock 0 = ⊤ := by
  have h := critical.recurrence clock (law4 critical (by norm_num [Rates.rate, critical]))
  exact h.2.2.2.1 (by norm_num [critical]) 0

-- Supercritical speed is 3 − 1 = 2 per unit of physical time, not 2/4 per tick.
example : ∀ᵐ y ∂above.law.prod P, Tendsto (fun t : ℝ≥0 =>
    ((Rates.polymer clock ([] : List (Fin 1)) t y).length : ℝ) / t) atTop (𝓝 2) := by
  have hp := law4 above (by norm_num [Rates.rate, above])
  obtain ⟨m, _, _, hu, _, h⟩ := above.composition_and_speed clock hp (by norm_num [above])
  have he := hu 2 (by norm_num) (by norm_num [Rates.ratio, above])
  subst m
  exact (h []).mono fun _ hx => hx.1

-- With two types, different removal rates matter. The attachment proportions would be 8/11
-- and 3/11, not the limiting composition 2/3 and 1/3.
private def two : Rates 1 where
  add i := if i = 0 then 2 else 3 / 4
  drop i := if i = 0 then 1 else 1 / 4
  push_pos := by intro i; split <;> norm_num
  drop_pos := by intro i; split <;> norm_num

example : ∀ᵐ y ∂two.law.prod P,
    Tendsto (fun t : ℝ≥0 => let w := Rates.polymer clock ([1] : List (Fin 2)) t y
                            (w.count 0 : ℝ) / w.length) atTop (𝓝 (2 / 3)) := by
  have ht : two.rate = 4 := by norm_num [Rates.rate, two, Fin.sum_univ_succ]
  have hp : HasLaw (clock.gap 0) (expMeasure two.rate) P := by rw [ht]; exact clipped 0
  obtain ⟨m, _, _, hu, _, h⟩ := two.composition_and_speed clock hp
    (by norm_num [two, Fin.sum_univ_succ])
  have he := hu 2 (by norm_num) (by norm_num [Rates.ratio, two, Fin.sum_univ_succ])
  subst m
  filter_upwards [h [1]] with y hy
  convert hy.2 0 using 2
  norm_num [two]

end CopolymerizationTest
