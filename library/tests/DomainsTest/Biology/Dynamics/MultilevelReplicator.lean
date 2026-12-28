/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MultilevelReplicator
import all Domains.Biology.Dynamics.MultilevelReplicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum

/-!
# Tests for the multilevel replicator dynamics of two-strategy social dilemmas

* Payoff tables: for the Hawk–Dove game `R = 3`, `S = 1`, `T = 5`, `P = 0`, a cooperator and a
  defector earn the same at `x = 1 / 3`, `π_C(x) - π_D(x) = 1 - 3 x`, `G(x) = 6 x - 3 x²`, and
  `α < 0 < β < |α|`; for the Stag Hunt `R = 4`, `S = 0`, `T = 3`, `P = 1`, they earn the same at
  `x = 1 / 2` and `G(x) = 1 + x + 2 x²`; for all payoffs, `G(0) = P` and `G(1) = R`; for the
  anti-coordination game `R = 1`, `S = 2`, `T = 3`, `P = 0`, `γ - (β + |α|) = R - S = -1`.
* The group-optimal composition: the average group payoff is at most its value at `7 / 8` for the
  Hawk–Dove game `R = 3`, `S = 2`, `T = 5`, `P = 0` (where `γ / (2 |α|) = 7 / 8`), and at most its
  value at `1` for the Hawk–Dove game `R = 3`, `S = 1`, `T = 5`, `P = 0` (where `γ = 2 |α|`).
* The constant function `1 / 3` meets the hypotheses of the within-group convergence theorem for
  the Hawk–Dove game `R = 3`, `S = 1`, `T = 5`, `P = 0`.
* The constant family at the Dirac mass at `0` solves the two-level replicator equation for all
  parameters.
* Hölder exponents: for the Dirac masses at `0` and `1`, the upper-limit and the limit-based
  exponents are `0` near the atom and `∞` near the other end; the zero measure has limit-based
  exponent `∞` near `1`; the Dirac mass at `0` has a regular tail with exponent `∞` near `1`.
  Some of these values are obtained from the regular-tail lemmas, and the comparison lemma is
  applied to the Dirac mass at `1`.
* Values of the unnormalized steady density: `32` at `x = 1 / 2` and `0` at `x = 1 / 4` for the
  Hawk–Dove game `R = 3`, `S = 1`, `T = 5`, `P = 0` at `λ = 2`, `θ = 1`; and `4` at `x = 1 / 2`
  for `R = 1`, `S = 0`, `T = 2`, `P = 0` (where `β = 0`) at `λ = 2`, `θ = 1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open Domains.Biology.Dynamics.MultilevelReplicator

namespace DomainsTest.Biology.Dynamics.MultilevelReplicator

/-! ### Payoff tables -/

example : cooperatorPayoff 3 1 (1 / 3) = defectorPayoff 5 0 (1 / 3) := by
  norm_num [cooperatorPayoff, defectorPayoff]

example (x : ℝ) : cooperatorPayoff 3 1 x - defectorPayoff 5 0 x = 1 - 3 * x := by
  rw [cooperatorPayoff_sub_defectorPayoff]
  ring

example (x : ℝ) : groupPayoff 3 1 5 0 x = 6 * x - 3 * x ^ 2 := by
  rw [groupPayoff_eq]
  ring

example : cooperatorPayoff 4 0 (1 / 2) = defectorPayoff 3 1 (1 / 2) := by
  norm_num [cooperatorPayoff, defectorPayoff]

example (x : ℝ) : groupPayoff 4 0 3 1 x = 1 + x + 2 * x ^ 2 := by
  rw [groupPayoff_eq]
  ring

example (R S T P : ℝ) : groupPayoff R S T P 0 = P ∧ groupPayoff R S T P 1 = R := by
  constructor <;> simp [groupPayoff, cooperatorPayoff, defectorPayoff]

example : (3 : ℝ) - 1 - 5 + 0 < 0 ∧ 0 < (1 : ℝ) - 0 ∧ (1 : ℝ) - 0 < |(3 : ℝ) - 1 - 5 + 0| :=
  hawkDove_parameters (by norm_num)

example : ((2 : ℝ) + 3 - 2 * 0) - ((2 - 0) + |(1 : ℝ) - 2 - 3 + 0|) = 1 - 2 ∧ (1 : ℝ) - 2 < 0 :=
  antiCoordination_threshold (Or.inl (by norm_num))

/-! ### Within-group dynamics -/

example : Tendsto (fun _ : ℝ => (1 / 3 : ℝ)) atTop (𝓝 (((1 : ℝ) - 0) / |(3 : ℝ) - 1 - 5 + 0|)) :=
  hawkDove_tendsto_withinGroupEquilibrium (by norm_num)
    (fun t _ => by
      convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 / 3 : ℝ) using 1
      norm_num [cooperatorPayoff, defectorPayoff])
    (by norm_num)

/-! ### A stationary solution -/

example (R S T P lam : ℝ) :
    IsTwoLevelSolution R S T P lam (diracProba 0) (fun _ => diracProba 0) := by
  refine ⟨fun _ _ => ?_, rfl, fun ψ _ t _ => ?_⟩
  · change Measure.dirac (0 : ℝ) (Icc 0 1)ᶜ = 0
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp)]
  · have hconst : (fun u : ℝ => ∫ x, ψ x ∂((fun _ : ℝ => diracProba (0 : ℝ)) u : Measure ℝ)) =
        fun _ => ψ 0 := by
      funext u
      exact integral_dirac ψ 0
    rw [hconst]
    convert hasDerivWithinAt_const t (Ici (0 : ℝ)) (ψ 0) using 1
    change ∫ x, (x * (1 - x) * (cooperatorPayoff R S x - defectorPayoff T P x) * deriv ψ x +
      lam * (groupPayoff R S T P x - ∫ y, groupPayoff R S T P y ∂(Measure.dirac (0 : ℝ))) *
        ψ x) ∂(Measure.dirac (0 : ℝ)) = 0
    rw [integral_dirac, integral_dirac]
    ring

/-! ### Hölder exponents of Dirac masses -/

example : holderExponentNearOne (Measure.dirac 1) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : ℝ≥0) ?_).trans (by simp)) zero_le
  have h : (fun y : ℝ => Measure.dirac (1 : ℝ) (Icc (1 - y) 1) /
      ENNReal.ofReal (y ^ ((0 : ℝ≥0) : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Icc (1 - y) 1 from ⟨by linarith, le_rfl⟩)]
    simp
  rw [limsup_congr h, limsup_const]
  exact one_pos

example : holderExponentNearOne (Measure.dirac 0) = ⊤ := by
  simp only [holderExponentNearOne, iInf_eq_top]
  intro Θ hΘ
  refine absurd hΘ (not_lt.2 (le_of_eq ?_))
  have h : (fun y : ℝ => Measure.dirac (0 : ℝ) (Icc (1 - y) 1) /
      ENNReal.ofReal (y ^ (Θ : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    rw [Measure.dirac_apply, Set.indicator_of_notMem fun h => by linarith [h.1, hy.2]]
    simp
  rw [limsup_congr h, limsup_const]

example : holderExponentNearZero (Measure.dirac 0) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : ℝ≥0) ?_).trans (by simp)) zero_le
  have h : (fun y : ℝ => Measure.dirac (0 : ℝ) (Icc 0 y) /
      ENNReal.ofReal (y ^ ((0 : ℝ≥0) : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Icc 0 y from ⟨le_rfl, hy.le⟩)]
    simp
  rw [limsup_congr h, limsup_const]
  exact one_pos

example : holderExponentNearZero (Measure.dirac 1) = ⊤ := by
  simp only [holderExponentNearZero, iInf_eq_top]
  intro Θ hΘ
  refine absurd hΘ (not_lt.2 (le_of_eq ?_))
  have h : (fun y : ℝ => Measure.dirac (1 : ℝ) (Icc 0 y) /
      ENNReal.ofReal (y ^ (Θ : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    rw [Measure.dirac_apply, Set.indicator_of_notMem fun h => by linarith [h.2, hy.2]]
    simp
  rw [limsup_congr h, limsup_const]

/-! ### Limit-based Hölder exponents of Dirac masses -/

example : limitHolderExponentNearOne (Measure.dirac 1) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : ℝ≥0) ⟨1, one_pos, ?_⟩).trans (by simp)) zero_le
  have h : (fun y : ℝ => Measure.dirac (1 : ℝ) (Icc (1 - y) 1) /
      ENNReal.ofReal (y ^ ((0 : ℝ≥0) : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Measure.dirac_apply_of_mem (show (1 : ℝ) ∈ Icc (1 - y) 1 from ⟨by linarith, le_rfl⟩)]
    simp
  exact (tendsto_congr' h).2 tendsto_const_nhds

private lemma tendsto_dirac_zero_tail (Θ : ℝ≥0) :
    Tendsto (fun y : ℝ => Measure.dirac (0 : ℝ) (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
  have h : (fun y : ℝ => Measure.dirac (0 : ℝ) (Icc (1 - y) 1) /
      ENNReal.ofReal (y ^ (Θ : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    rw [Measure.dirac_apply, Set.indicator_of_notMem fun h => by linarith [h.1, hy.2]]
    simp
  exact (tendsto_congr' h).2 tendsto_const_nhds

example : HasRegularTailNearOne (Measure.dirac 0) ⊤ :=
  fun Θ => ⟨fun _ => tendsto_dirac_zero_tail Θ, fun h => absurd h (not_lt.2 le_top)⟩

example : limitHolderExponentNearOne (Measure.dirac 0) = ⊤ :=
  limitHolderExponentNearOne_eq_of_hasRegularTailNearOne
    fun Θ => ⟨fun _ => tendsto_dirac_zero_tail Θ, fun h => absurd h (not_lt.2 le_top)⟩

example : holderExponentNearOne (Measure.dirac 0) = ⊤ :=
  holderExponentNearOne_eq_of_hasRegularTailNearOne
    fun Θ => ⟨fun _ => tendsto_dirac_zero_tail Θ, fun h => absurd h (not_lt.2 le_top)⟩

example : holderExponentNearOne (Measure.dirac 1) ≤ limitHolderExponentNearOne (Measure.dirac 1) :=
  holderExponentNearOne_le_limitHolderExponentNearOne _

example : limitHolderExponentNearZero (Measure.dirac 0) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : ℝ≥0) ⟨1, one_pos, ?_⟩).trans (by simp)) zero_le
  have h : (fun y : ℝ => Measure.dirac (0 : ℝ) (Icc 0 y) /
      ENNReal.ofReal (y ^ ((0 : ℝ≥0) : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Icc 0 y from ⟨le_rfl, hy.le⟩)]
    simp
  exact (tendsto_congr' h).2 tendsto_const_nhds

example : limitHolderExponentNearZero (Measure.dirac 1) = ⊤ := by
  simp only [limitHolderExponentNearZero, iInf_eq_top]
  intro Θ hΘ
  obtain ⟨L, hL, hT⟩ := hΘ
  have h : (fun y : ℝ => Measure.dirac (1 : ℝ) (Icc 0 y) /
      ENNReal.ofReal (y ^ (Θ : ℝ))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    rw [Measure.dirac_apply, Set.indicator_of_notMem fun h => by linarith [h.2, hy.2]]
    simp
  exact absurd (tendsto_nhds_unique hT ((tendsto_congr' h).2 tendsto_const_nhds)) hL.ne'

example : limitHolderExponentNearOne (0 : Measure ℝ) = ⊤ :=
  limitHolderExponentNearOne_eq_of_hasRegularTailNearOne fun _ =>
    ⟨fun _ => by simp, fun h => absurd h (not_lt.2 le_top)⟩

/-! ### The group-optimal composition -/

example (x : ℝ) : groupPayoff 3 2 5 0 x ≤ groupPayoff 3 2 5 0 (7 / 8) := by
  have h := groupPayoff_le_groupPayoff_optimum (R := 3) (S := 2) (T := 5) (P := 0)
    (by norm_num) x
  have hx : ((2 : ℝ) + 5 - 2 * 0) / (2 * |(3 : ℝ) - 2 - 5 + 0|) = 7 / 8 := by
    norm_num [abs_of_neg]
  rwa [hx] at h

example (x : ℝ) : groupPayoff 3 1 5 0 x ≤ groupPayoff 3 1 5 0 1 := by
  have h := groupPayoff_le_groupPayoff_optimum (R := 3) (S := 1) (T := 5) (P := 0)
    (by norm_num) x
  have hx : ((1 : ℝ) + 5 - 2 * 0) / (2 * |(3 : ℝ) - 1 - 5 + 0|) = 1 := by
    norm_num [abs_of_neg]
  rwa [hx] at h

/-! ### A steady density -/

example : hawkDoveSteadyDensity 3 1 5 0 2 1 (1 / 2) = 32 := by
  have hcond : (1 - 0 : ℝ) / |3 - 1 - 5 + 0| < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by
    norm_num [abs_of_neg]
  rw [hawkDoveSteadyDensity, ite_eq_left hcond]
  have habs : |(3 : ℝ) - 1 - 5 + 0| = 3 := by norm_num [abs_of_neg]
  rw [habs]
  norm_num [Real.rpow_neg, Real.rpow_natCast]

example : hawkDoveSteadyDensity 3 1 5 0 2 1 (1 / 4) = 0 := by
  rw [hawkDoveSteadyDensity]
  refine ite_eq_right ?_
  norm_num [abs_of_neg]

example : hawkDoveSteadyDensity 1 0 2 0 2 1 (1 / 2) = 4 := by
  have hcond : ((0 : ℝ) - 0) / |1 - 0 - 2 + 0| < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by
    norm_num
  rw [hawkDoveSteadyDensity, ite_eq_left hcond]
  norm_num [Real.rpow_neg_one]

end DomainsTest.Biology.Dynamics.MultilevelReplicator
