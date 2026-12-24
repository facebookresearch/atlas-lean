/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugWindowTumorControlExistsIsOptimal
import DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for drug-window optimal controls and their adjoints

`exists_isOptimal` is applied to the unit-ball problems of
`DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl`. With initial density `y₀ ≡ 1`,
horizon two and loading time one, both window inequalities constrain the optimal supply, which
therefore is not zero. With `y₀ ≡ 0` the optimum costs at most the constant loading infusion. When
the floor starts after the horizon, the optimal cost is zero.
-/

open Real Set MeasureTheory
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl
  DomainsTest.Biology.CancerGenomics.DrugWindowTumorControl
open WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

namespace DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsIsOptimal

private theorem active_windowCompatible (y₀ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (ballProblem y₀ 2 1).WindowCompatible := by
  change (1 - exp (-1 * 2)) / (1 - exp (-1 * 1)) * (2 / 5) ≤ 4 / 5
  have he : exp (-1 * 2) = exp (-1 * 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
  have h1 : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h0 := exp_pos (-1 * 1)
  rw [he]
  generalize exp (-1 * 1) = e at h1 h0 ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (1 - e)]

/-- With `y₀ ≡ 1`, `T = 2` and `t₀ = 1` an optimal triple exists. Its supply is square
integrable and not zero, its density solves the state equation, its concentration is at most
`s₊ = 4/5` at `t = 1/2` and at least `s₋ = 2/5` at `t = 3/2`, and its cost is at most that of
every admissible triple. -/
example : ∃ y g u, MemLp u 2 (volume.restrict (Ioo 0 2)) ∧ u ≠ (fun _ => 0) ∧
    (ballProblem (fun _ => 1) 2 1).IsState u y g ∧
    drugConcentration 1 u (1 / 2) ≤ 4 / 5 ∧ 2 / 5 ≤ drugConcentration 1 u (3 / 2) ∧
    ∀ y' g' u', (ballProblem (fun _ => 1) 2 1).IsAdmissible y' g' u' →
      (ballProblem (fun _ => 1) 2 1).cost y u ≤ (ballProblem (fun _ => 1) 2 1).cost y' u' := by
  obtain ⟨y, g, u, ⟨hu, hs, hup, hlo⟩, hmin⟩ := exists_isOptimal _
    (ballProblem_hypotheses (memLp_const 1) two_pos one_pos) (active_windowCompatible _)
  have hfloor : 2 / 5 ≤ drugConcentration 1 u (3 / 2) :=
    hlo (3 / 2) (by norm_num [ballProblem, ballModel])
  refine ⟨y, g, u, hu, fun h => ?_, hs, hup (1 / 2) (by norm_num [ballProblem, ballModel]),
    hfloor, hmin⟩
  rw [h, drugConcentration_zero_supply] at hfloor
  norm_num at hfloor

private theorem active_loading_admissible :
    (ballProblem (fun _ => 0) 2 1).IsAdmissible (fun _ _ => 0) (fun _ _ => 0)
      (fun _ => loadingRate 1 1 (2 / 5)) :=
  ⟨memLp_const _, isWeakSolution_zero (Filter.Eventually.of_forall fun _ => rfl),
    inWindow_loadingRate one_pos one_pos (by norm_num [ballProblem]) (active_windowCompatible _)⟩

/-- With `y₀ ≡ 0`, `T = 2` and `t₀ = 1` an optimal triple exists, and its cost is at most that of
the constant loading infusion `loadingRate 1 1 (2/5)` with the zero state. -/
example : ∃ y g u, (ballProblem (fun _ => 0) 2 1).IsAdmissible y g u ∧
    (ballProblem (fun _ => 0) 2 1).cost y u ≤
      (ballProblem (fun _ => 0) 2 1).cost (fun _ _ => 0) (fun _ => loadingRate 1 1 (2 / 5)) := by
  obtain ⟨y, g, u, hadm, hmin⟩ := exists_isOptimal _
    (ballProblem_hypotheses (memLp_const 0) two_pos one_pos) (active_windowCompatible _)
  exact ⟨y, g, u, hadm, hmin _ _ _ active_loading_admissible⟩

/-- With `y₀ ≡ 0`, `T = 1` and `t₀ = 2` the floor never applies; the optimal triple given by the
theorem costs `0`, the cost of the zero triple. -/
example : ∃ y g u, (ballProblem (fun _ => 0) 1 2).IsOptimal y g u ∧
    (ballProblem (fun _ => 0) 1 2).cost y u = 0 := by
  obtain ⟨y, g, u, h⟩ := exists_isOptimal _
    (ballProblem_hypotheses (memLp_const 0) one_pos two_pos) late_compatible
  refine ⟨y, g, u, h, le_antisymm ?_ (Problem.cost_nonneg _ (by norm_num [ballProblem]) y u)⟩
  exact (h.2 _ _ _ late_admissible).trans late_cost_zero.le

-- A competing adjoint recovers the same supply, even though each spatial component is only
-- specified almost everywhere. Its scalar terminal value is fixed pointwise.
example {n : ℕ} {P : Problem n} (hP : P.Hypotheses) (hd : ContDiff ℝ 1 P.d)
    {ε : ℝ} (hε : 0 < ε) {y g u} (h : P.IsPenaltyOptimal ε y g u) {q k v}
    (hv : P.IsAdjointState ε y u q k v) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 P.T), P.controlCost * u t = v t) ∧ v P.T = 0 := by
  obtain ⟨p, l, w, _, hu, huniq⟩ := exists_isAdjointState P hP hd hε h
  obtain ⟨_, _, he⟩ := huniq q k v hv
  constructor
  · filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with t ht hI
    change u t = w t / P.controlCost at ht
    rw [he (Ioo_subset_Icc_self hI), ht]
    field_simp [hP.controlCost_pos.ne']
  · simpa using hv.2.2 P.T ⟨hP.T_pos.le, le_rfl⟩

-- The concrete zero optimum has an adjoint without assuming one. Every adjoint has the
-- same initial scalar value, although the control identity constrains only the open interval.
example {ε : ℝ} (hε : 0 < ε) :
    let P := ballProblem (fun _ => 0) 1 2
    ∃! a : ℝ, ∃ p k v, P.IsAdjointState ε (fun _ _ => 0) (fun _ => 0) p k v ∧ v 0 = a := by
  intro P
  have hd : ContDiff ℝ 1 P.d := by
    change ContDiff ℝ 1 (fun s : ℝ => 1 / 5 - s)
    fun_prop
  obtain ⟨p, k, v, hv, _, huniq⟩ := exists_isAdjointState P
    (ballProblem_hypotheses (memLp_const 0) one_pos two_pos) hd hε (late_isPenaltyOptimal hε)
  refine ⟨v 0, ⟨p, k, v, hv, rfl⟩, ?_⟩
  rintro _ ⟨q, l, w, hw, rfl⟩
  exact (huniq q l w hw).2.2 ⟨le_rfl, zero_le_one⟩

end DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsIsOptimal
