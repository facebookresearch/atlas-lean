/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FounderEventRecessiveDisease
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-! # Tests for the fraction of recessive disease due to founder events

All the examples use the uniform probability `P` on `Fin 20`, under which a set of `k` outcomes
has probability `k / 20`. -/

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.FounderEventRecessiveDisease.Tests

open MeasureTheory ProbabilityTheory

local notation "P" => (uniformOn Set.univ : Measure (Fin 20))

private theorem P_real (t : Finset (Fin 20)) : (P).real (t : Set (Fin 20)) = t.card / 20 := by
  rw [measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
    ENNReal.toReal_div]
  simp

private theorem P_cond_real (s t : Finset (Fin 20)) :
    P[|(s : Set (Fin 20))].real (t : Set (Fin 20)) = (s.card / 20 : ℝ)⁻¹ * ((s ∩ t).card / 20) := by
  rw [measureReal_def, cond_apply (Finset.measurableSet _), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← Finset.coe_inter, P_real, P_real]

/-! ### A worked example

Consanguinity `C = {0, 1}` has probability `F = 1/10`. The founder event `B = {2, …, 7}` has
probability `6/20 = D * (1 - F)` with `D = 1/3`, its conditional probability given `Cᶜ`. The cases
`K = {0, 2, 3, 4}` take half of the outcomes of each route, `q = 1/2`. The founder event accounts
for `(3/10) / (1/10 + 3/10) = 3/4` of the cases. This is a non-vacuity witness for
`recessive_fraction_founder_events`, with `0 < F < 1`, `0 < D < 1` and `0 < q < 1`. -/

private def C₁ : Finset (Fin 20) := {0, 1}
private def B₁ : Finset (Fin 20) := {2, 3, 4, 5, 6, 7}
private def K₁ : Finset (Fin 20) := {0, 2, 3, 4}

private theorem C₁_real : (P).real (C₁ : Set (Fin 20)) = 1 / 10 := by
  rw [P_real, show C₁.card = 2 from rfl]
  norm_num

private theorem compl_C₁_real : (P).real (C₁ : Set (Fin 20))ᶜ = 9 / 10 := by
  rw [← Finset.coe_compl, P_real, show C₁ᶜ.card = 18 from rfl]
  norm_num

private theorem founder₁_real : (P).real ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 3 / 10 := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, P_real, show (C₁ᶜ ∩ B₁).card = 6 from rfl]
  norm_num

private theorem hD₁ :
    (P).real ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 1 / 3 * (P).real (C₁ : Set (Fin 20))ᶜ := by
  rw [founder₁_real, compl_C₁_real]
  norm_num

private theorem hcase₁ : (K₁ : Set (Fin 20)) ⊆ C₁ ∪ ((C₁ : Set (Fin 20))ᶜ ∩ B₁) := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, ← Finset.coe_union, Finset.coe_subset]
  decide

private theorem hqC₁ :
    (P).real ((K₁ : Set (Fin 20)) ∩ C₁) = 1 / 2 * (P).real (C₁ : Set (Fin 20)) := by
  rw [C₁_real, ← Finset.coe_inter, P_real, show (K₁ ∩ C₁).card = 1 from rfl]
  norm_num

private theorem hqB₁ : (P).real ((K₁ : Set (Fin 20)) ∩ ((C₁ : Set (Fin 20))ᶜ ∩ B₁)) =
    1 / 2 * (P).real ((C₁ : Set (Fin 20))ᶜ ∩ B₁) := by
  rw [founder₁_real, ← Finset.coe_compl, ← Finset.coe_inter, ← Finset.coe_inter, P_real,
    show (K₁ ∩ (C₁ᶜ ∩ B₁)).card = 3 from rfl]
  norm_num

example : P[|(K₁ : Set (Fin 20))].real ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 3 / 4 := by
  rw [recessive_fraction_founder_events (Finset.measurableSet _) (Finset.measurableSet _) C₁_real
    hD₁ hcase₁ (by norm_num : (1 / 2 : ℝ) ≠ 0) hqC₁ hqB₁]
  norm_num

-- The same value, computed directly: `3` of the `4` cases are on the founder route.
example : P[|(K₁ : Set (Fin 20))].real ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 3 / 4 := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, P_cond_real, show K₁.card = 4 from rfl,
    show (K₁ ∩ (C₁ᶜ ∩ B₁)).card = 3 from rfl]
  norm_num

/-! ### Conditioning on recent identity by descent

With `K = C ∪ (Cᶜ ∩ B)` and `q = 1`, every recent identity by descent is a case, and the theorem
gives the share `D * (1 - F) / (F + D * (1 - F)) = 3/4` of the founder route among the outcomes
identical by descent through either route. -/

example : P[|(C₁ : Set (Fin 20)) ∪ ((C₁ : Set (Fin 20))ᶜ ∩ B₁)].real
    ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 3 / 4 := by
  rw [recessive_fraction_founder_events (Finset.measurableSet _) .of_discrete C₁_real hD₁
    subset_rfl one_ne_zero (by rw [Set.union_inter_cancel_left, one_mul])
    (by rw [Set.union_inter_cancel_right, one_mul])]
  norm_num

/-! ### Boundary cases -/

/- No consanguinity, `F = 0` (`C = ∅`), with the founder event `B = {0, …, 5}` of probability
`D = 3/10` and the cases `K = {0, 1, 2}` (`q = 1/2`): every case is due to the founder event, as
the source's table gives `100%` for the groups with `F = 0` and `D > 0`. -/

private def B₀ : Finset (Fin 20) := {0, 1, 2, 3, 4, 5}
private def K₀ : Finset (Fin 20) := {0, 1, 2}

private theorem B₀_real : (P).real (B₀ : Set (Fin 20)) = 3 / 10 := by
  rw [P_real, show B₀.card = 6 from rfl]
  norm_num

private theorem K₀_real : (P).real (K₀ : Set (Fin 20)) = 3 / 20 := by
  rw [P_real, show K₀.card = 3 from rfl]
  norm_num

private theorem K₀_subset_B₀ : (K₀ : Set (Fin 20)) ⊆ B₀ := by
  rw [Finset.coe_subset]
  decide

example : P[|(K₀ : Set (Fin 20))].real ((∅ : Set (Fin 20))ᶜ ∩ B₀) = 1 := by
  rw [recessive_fraction_founder_events (D := 3 / 10) (q := 1 / 2) .empty (Finset.measurableSet _)
    measureReal_empty (by rw [Set.compl_empty, Set.univ_inter, probReal_univ, B₀_real, mul_one])
    (by rw [Set.compl_empty, Set.univ_inter, Set.empty_union]; exact K₀_subset_B₀) (by norm_num)
    (by simp)
    (by rw [Set.compl_empty, Set.univ_inter, Set.inter_eq_left.2 K₀_subset_B₀, K₀_real, B₀_real]
        norm_num)]
  norm_num

/- No founder event, `D = 0` (`B = ∅`), with consanguinity `C = {0, 1}` (`F = 1/10`) and the cases
`K = {0}` (`q = 1/2`): no case is due to the founder event. -/

example : P[|(({0} : Finset (Fin 20)) : Set (Fin 20))].real ((C₁ : Set (Fin 20))ᶜ ∩ ∅) = 0 := by
  rw [recessive_fraction_founder_events (D := 0) (q := 1 / 2) (Finset.measurableSet _)
    (Finset.measurableSet _) C₁_real (by simp)
    (by rw [Set.inter_empty, Set.union_empty, Finset.coe_subset]; decide) (by norm_num)
    (by
      rw [← Finset.coe_inter, P_real, C₁_real,
        show ({0} ∩ C₁ : Finset (Fin 20)).card = 1 from rfl]
      norm_num)
    (by simp)]
  norm_num

/- Complete consanguinity, `F = 1` (`C` is every outcome): every case is due to consanguinity,
whatever the value, here `D = 1/2`, given to the conditional probability of `B` given the null
event `Cᶜ`. -/

example : P[|(Set.univ : Set (Fin 20))].real ((Set.univ : Set (Fin 20))ᶜ ∩ Set.univ) = 0 := by
  rw [recessive_fraction_founder_events (F := 1) (D := 1 / 2) (q := 1) .univ .univ probReal_univ
    (by simp) Set.subset_union_left one_ne_zero (by simp) (by simp)]
  norm_num

/- No recent identity by descent, `F = D = 0` (`C = B = ∅`): no case occurs (`K = ∅`), and both
sides of the identity are `0`. -/

example :
    P[|(∅ : Set (Fin 20))].real ((∅ : Set (Fin 20))ᶜ ∩ ∅) = 0 * (1 - 0) / (0 + 0 * (1 - 0)) :=
  recessive_fraction_founder_events (q := 1) .empty .empty (by simp) (by simp)
    (Set.empty_subset _) one_ne_zero (by simp) (by simp)

example : P[|(∅ : Set (Fin 20))].real ((∅ : Set (Fin 20))ᶜ ∩ ∅) = 0 := by
  simp

example : (0 : ℝ) * (1 - 0) / (0 + 0 * (1 - 0)) = 0 := by
  simp

/-! ### The probability of a case must be the same for both routes

With consanguinity `C = {0, 1}` and the founder event `B = {2, …, 7}` as in the worked example, the
cases `K = {0, 1, 2}` take every outcome of `C` but only `1/6` of those of `Cᶜ ∩ B`. The founder
event then accounts for `1/3` of the cases, not `D * (1 - F) / (F + D * (1 - F)) = 3/4`: the
hypothesis that both routes produce a case with the same probability `q` cannot be dropped. -/

example : P[|(({0, 1, 2} : Finset (Fin 20)) : Set (Fin 20))].real
    ((C₁ : Set (Fin 20))ᶜ ∩ B₁) = 1 / 3 := by
  rw [← Finset.coe_compl, ← Finset.coe_inter, P_cond_real,
    show ({0, 1, 2} : Finset (Fin 20)).card = 3 from rfl,
    show ({0, 1, 2} ∩ (C₁ᶜ ∩ B₁) : Finset (Fin 20)).card = 1 from rfl]
  norm_num

example : (1 / 3 : ℝ) * (1 - 1 / 10) / (1 / 10 + 1 / 3 * (1 - 1 / 10)) = 3 / 4 := by
  norm_num

end Domains.Biology.PopulationGenetics.FounderEventRecessiveDisease.Tests
