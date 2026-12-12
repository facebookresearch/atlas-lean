/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ParticleBalances.AggregationBreakage
import Domains.Chemistry.ParticleBalances.ExplicitEuler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two-bin checks for the explicit Euler step -/

open Chemistry.ParticleBalances
open scoped BigOperators

namespace DomainsTest.Chemistry.ParticleBalances

private noncomputable def monomers (k : Fin 2) : ℝ := if k = 0 then 1 else 0

private noncomputable def kernel (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 2 else 0

private noncomputable def breakage (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 2

-- The inactive monomer column is negative on purpose. An active dimer yields two monomers.
private noncomputable def daughters (k i : Fin 2) : ℝ :=
  if i = 0 then -7 else if k = 0 then 2 else 0

private noncomputable def euler (n b : Fin 2 → ℝ) (Δt : ℝ) (k : Fin 2) : ℝ :=
  n k + Δt * (aggregationBreakageGain n kernel b daughters k -
    aggregationBreakageLoss n kernel b k * n k)

private theorem loss_at_unit_state (K : Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ) (k : Fin 2) :
    aggregationBreakageLoss (fun _ ↦ 1) K b k = (∑ j, K k j) + b k := by
  simpa only [mul_one] using aggregation_breakage_loss_mul_eq (fun _ ↦ 1) K b k

-- At equality in the bound, all monomers disappear and the diagonal gain is halved.
example : euler monomers (fun _ ↦ 0) (1 / 2) 0 = 0 ∧
    euler monomers (fun _ ↦ 0) (1 / 2) 1 = 1 / 2 := by
  simp only [euler, aggregation_breakage_rate_eq]
  norm_num [monomers, kernel, Fin.sum_univ_two]

-- The roadmap's negative-component witness, realized with both processes active.
example : aggregationBreakageGain (fun _ ↦ 1) kernel breakage daughters 0 = 1 ∧
    aggregationBreakageLoss (fun _ ↦ 1) kernel breakage 0 = 2 ∧
    euler (fun _ ↦ 1) breakage 2 0 = -1 := by
  have hLoss : aggregationBreakageLoss (fun _ ↦ 1) kernel breakage 0 = 2 := by
    rw [loss_at_unit_state]
    norm_num [kernel, breakage, Fin.sum_univ_two]
  have hRate := aggregation_breakage_rate_eq (fun _ ↦ 1) kernel breakage daughters 0
  norm_num [kernel, breakage, daughters, Fin.sum_univ_two] at hRate
  refine ⟨?_, hLoss, ?_⟩
  · rw [hLoss] at hRate
    have hGain := sub_eq_iff_eq_add.mp hRate
    norm_num at hGain
    exact hGain
  · norm_num [euler, hRate]

-- Independently check the mass-weighted sum with both processes active.
example : euler (fun _ ↦ 1) breakage (1 / 2) 0 + 2 * euler (fun _ ↦ 1) breakage (1 / 2) 1 = 3 := by
  simp only [euler, aggregation_breakage_rate_eq]
  norm_num [kernel, breakage, daughters, Fin.sum_univ_two]

-- A step at the bound need not conserve mass: remove the daughter gain of a breaking dimer.
example :
    (∀ k : Fin 2, 2 * aggregationBreakageLoss (fun _ ↦ 1) (fun _ _ ↦ 0) breakage k ≤ 1) ∧
    (∑ k : Fin 2, (↑(k.val + 1 : ℕ) : ℝ) *
      (1 + 2 * (aggregationBreakageGain (fun _ ↦ 1) (fun _ _ ↦ 0) breakage (fun _ _ ↦ 0) k -
        aggregationBreakageLoss (fun _ ↦ 1) (fun _ _ ↦ 0) breakage k * 1))) = 1 := by
  constructor
  · intro k
    rw [loss_at_unit_state]
    fin_cases k <;> norm_num [breakage]
  · simp only [aggregation_breakage_rate_eq]
    norm_num [breakage, Fin.sum_univ_two]

example (k : Fin 2) : euler (fun _ ↦ 1) breakage 0 k = 1 := by simp [euler]

-- Client: positivity at the limiting step length, with a signed inactive daughter column.
example (k : Fin 2) : 0 ≤ euler (fun _ ↦ 1) breakage (1 / 2) k := by
  have hK : ∀ i j, 0 ≤ kernel i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [kernel]
  have hb : ∀ i, 0 ≤ breakage i := by
    intro i
    fin_cases i <;> norm_num [breakage]
  have hd : ∀ i, 0 < breakage i → ∀ j, 0 ≤ daughters j i := by
    intro i hi j
    fin_cases i <;> fin_cases j <;> norm_num [breakage, daughters] at *
  have hstep : ∀ i, (1 / 2 : ℝ) * aggregationBreakageLoss (fun _ ↦ 1) kernel breakage i ≤ 1 := by
    intro i
    rw [loss_at_unit_state]
    fin_cases i <;> norm_num [kernel, breakage, Fin.sum_univ_two]
  exact (aggregation_breakage_euler_nonneg (fun _ ↦ 1) kernel breakage daughters (1 / 2)
    (fun _ ↦ zero_le_one) hK hb hd (by norm_num)).2.2.1 hstep k

-- Apply the page-level statement to the same step, passing the nonnegativity of gains and
-- losses as hypotheses after deriving their signs from the model.
example (k : Fin 2) : 0 ≤ euler (fun _ ↦ 1) breakage (1 / 2) k := by
  have hK : ∀ i j, 0 ≤ kernel i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [kernel]
  have hb : ∀ i, 0 ≤ breakage i := by
    intro i
    fin_cases i <;> norm_num [breakage]
  have hd : ∀ i, 0 < breakage i → ∀ j, 0 ≤ daughters j i := by
    intro i hi j
    fin_cases i <;> fin_cases j <;> norm_num [breakage, daughters] at *
  have hsign := (aggregation_breakage_euler_nonneg (fun _ ↦ 1) kernel breakage daughters (1 / 2)
    (fun _ ↦ zero_le_one) hK hb hd (by norm_num)).1
  have hstep : ∀ i, (1 / 2 : ℝ) * aggregationBreakageLoss (fun _ ↦ 1) kernel breakage i ≤ 1 := by
    intro i
    rw [loss_at_unit_state]
    fin_cases i <;> norm_num [kernel, breakage, Fin.sum_univ_two]
  exact (aggregation_breakage_euler_step_nonneg (fun _ ↦ 1) kernel breakage daughters (1 / 2)
    (fun _ ↦ zero_le_one) (fun i ↦ (hsign i).1) (fun i ↦ (hsign i).2) (by norm_num)).2.1 hstep k

-- The split gain and loss express the same right-hand side as the continuous model's API.
open Set in
example {M : ℕ} {s : Set ℝ} (hs : Convex ℝ s) (n : Fin M → ℝ → ℝ)
    (K : Fin M → Fin M → ℝ) (b : Fin M → ℝ) (d : Fin M → Fin M → ℝ)
    (hn : ∀ k t, t ∈ s → 0 ≤ n k t) (hcont : ∀ k, ContinuousOn (n k) s)
    (hK : ∀ i j, 0 ≤ K i j) (hsymm : ∀ i j, K i j = K j i)
    (hcut : ∀ i j, M < (i.val + 1) + (j.val + 1) → K i j = 0) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 < b i → ∀ j, 0 ≤ d j i) (hsupp : ∀ i, 0 < b i → ∀ j, i ≤ j → d j i = 0)
    (hmass : ∀ i, 0 < b i → ∑ j, (↑(j.val + 1 : ℕ) : ℝ) * d j i = ↑(i.val + 1 : ℕ))
    (hsol : ∀ t ∈ interior s, ∀ k, HasDerivWithinAt (n k)
      (aggregationBreakageGain (fun i ↦ n i t) K b d k -
        aggregationBreakageLoss (fun i ↦ n i t) K b k * n k t) (interior s) t) :
    ∀ t ∈ s, ∀ u ∈ s,
      (∑ k, (↑(k.val + 1 : ℕ) : ℝ) * n k t) = ∑ k, (↑(k.val + 1 : ℕ) : ℝ) * n k u := by
  refine (mass_conservation_and_particle_count_monotonicity hs n K b d
    hn hcont hK hsymm hcut hb hd hsupp hmass ?_).1
  intro t ht k
  simpa only [aggregation_breakage_rate_eq] using hsol t ht k

end DomainsTest.Chemistry.ParticleBalances
