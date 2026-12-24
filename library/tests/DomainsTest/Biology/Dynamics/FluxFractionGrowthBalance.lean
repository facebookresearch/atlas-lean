/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.FluxFractionGrowthBalance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the flux-fraction formulation of growth balance analysis

A cell with one metabolite `m` (row `0`) and the protein row `a` (row `1`), a transport
reaction `s` (column `0`) that makes `m`, and the ribosome `r` (column `1`) that turns `m` into
protein: `M = !![1, -1; 0, 1]`, with column sums `1` and `0`. The transport's turnover time is
`1` and the ribosome's is `1 + 1 / c_m`, defined where `c_m > 0`. The model satisfies every
hypothesis of `fluxFractionFormulationOfGrowthBalanceAnalysis`, at density `ρ = 1`.

Its feasible flux fractions are the `f = (1, t)` with `0 ≤ t < 1`, where the growth function is
`t (1 - t) / (1 + t - t²)`; its maximum `1/5` is attained at `t = 1/2`. The balanced growth state
with growth rate `1/5`, concentrations `(1/2, 1/2)`, protein concentrations `(1/5, 3/10)` and
fluxes `(1/5, 1/10)` has these flux fractions. The tests use only the specification that the
type of the construction carries, so they hold for every value of that type. The components of
the construction `F` are `F.1` (balanced growth states), `F.2.1` (biomass fractions), `F.2.2.1`
(flux fractions), `F.2.2.2.1` (turnover times), `F.2.2.2.2.1` (the growth domain),
`F.2.2.2.2.2.1` (the growth function), `F.2.2.2.2.2.2.1` (feasible flux fractions) and
`F.2.2.2.2.2.2.2.1` (the maximizer predicate).

The last tests apply `fluxFractionFormulation` at density `0`, which the hypotheses exclude.
-/

namespace DomainsTest.Biology.FluxFractionGrowthBalance

open WantedExt.Biology.FluxFractionGrowthBalanceWanted
open Matrix

/-! ### The model -/

-- Mass fractions: rows `m`, `a`; columns `s`, `r`.
private def M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]

-- Turnover times: `1` for the transport, `1 + 1 / c_m` for the ribosome.
private noncomputable def τ (c : Fin 2 → ℝ) (_ : Unit) : Fin 2 → ℝ := ![1, 1 + 1 / c 0]

-- The turnover times are taken as defined where the metabolite concentration is positive.
private def D (c : Fin 2 → ℝ) (_ : Unit) : Prop := 0 < c 0

private theorem M_protein_row : ∀ j, j ≠ (1 : Fin 2) → M 1 j = 0 := by
  intro j hj
  fin_cases j <;> simp_all [M]

private theorem M_ribosome_pos : 0 < M 1 1 := by simp [M]

private theorem ribosome_not_transport : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by simp

private theorem columnSums_ribosome : columnSums M 1 = 0 := by
  simp [columnSums, M, Fin.sum_univ_two]

private theorem columnSums_enzyme :
    ∀ j, j ≠ (1 : Fin 2) → j ∉ ({0} : Set (Fin 2)) → columnSums M j = 0 := by
  intro j h1 h0
  fin_cases j <;> simp_all

private theorem columnSums_transport : ∀ j ∈ ({0} : Set (Fin 2)), columnSums M j ≠ 0 := by
  simp [columnSums, M, Fin.sum_univ_two]

private theorem τ_ne_zero : ∀ c, D c () → ∀ j, τ c () j ≠ 0 := by
  intro c hc j
  have hc : 0 < c 0 := hc
  fin_cases j
  · simp [τ]
  · have : 0 < 1 + 1 / c 0 := by positivity
    simpa [τ] using this.ne'

-- The flux-fraction formulation of the model at density `1`.
private noncomputable def F :=
  fluxFractionFormulationOfGrowthBalanceAnalysis M τ D 1 1 {0} 1 () one_pos M_protein_row
    M_ribosome_pos ribosome_not_transport columnSums_ribosome columnSums_enzyme columnSums_transport
    τ_ne_zero

/-! ### The specification carried by the type of `F` -/

private theorem state_eq : F.1 = IsBalancedGrowthState M τ D 1 1 () :=
  F.2.2.2.2.2.2.2.2.1

private theorem biomass_eq : F.2.1 = biomassFractions 1 :=
  F.2.2.2.2.2.2.2.2.2.1

private theorem flux_eq : F.2.2.1 = fun μ v => fluxFractions μ 1 v :=
  F.2.2.2.2.2.2.2.2.2.2.1

private theorem turnover_eq : F.2.2.2.1 = fractionTurnover M τ 1 () :=
  F.2.2.2.2.2.2.2.2.2.2.2.1

private theorem domain_eq :
    F.2.2.2.2.1 = {f | D ((1 : ℝ) • (M *ᵥ f)) () ∧ f ⬝ᵥ F.2.2.2.1 f ≠ 0} :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem growth_eq (f : Fin 2 → ℝ) (hf : f ∈ F.2.2.2.2.1) :
    F.2.2.2.2.2.1 f = growthFunction M τ 1 1 1 () f :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f hf

private theorem feasible_eq : F.2.2.2.2.2.2.1 = feasibleFluxFractions M τ D 1 () :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem maximizer_iff (f : Fin 2 → ℝ) :
    F.2.2.2.2.2.2.2.1 f ↔ f ∈ F.2.2.2.2.2.2.1 ∩ F.2.2.2.2.1 ∧
      IsMaxOn F.2.2.2.2.2.1 (F.2.2.2.2.2.2.1 ∩ F.2.2.2.2.1) f :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 f

/-! ### The model's formulas -/

private theorem mulVec_M (f : Fin 2 → ℝ) : M *ᵥ f = ![f 0 - f 1, f 1] := by
  ext i
  fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem fractionTurnover_M (f : Fin 2 → ℝ) :
    fractionTurnover M τ 1 () f = ![1, 1 + 1 / (f 0 - f 1)] := by
  simp [fractionTurnover, τ, mulVec_M]

private theorem growthFunction_M (f : Fin 2 → ℝ) :
    growthFunction M τ 1 1 1 () f = f 1 / (f 0 + f 1 * (1 + 1 / (f 0 - f 1))) := by
  rw [growthFunction, fractionTurnover_M]
  simp [M, dotProduct, Fin.sum_univ_two]

private theorem mem_feasible_iff (f : Fin 2 → ℝ) :
    f ∈ feasibleFluxFractions M τ D 1 () ↔
      f 1 < f 0 ∧ f 0 = 1 ∧ 0 ≤ f 0 ∧ 0 ≤ f 1 * (1 + 1 / (f 0 - f 1)) ∧ 0 ≤ f 1 := by
  simp only [feasibleFluxFractions, Set.mem_ofPred_eq, D, one_smul, mulVec_M]
  constructor
  · rintro ⟨hD, hγ, hpos, hMf⟩
    refine ⟨by simpa using hD, ?_, ?_, ?_, ?_⟩
    · simpa [columnSums, M, dotProduct, Fin.sum_univ_two] using hγ
    · simpa [fractionTurnover_M] using hpos 0
    · simpa [fractionTurnover_M] using hpos 1
    · simpa using hMf 1
  · rintro ⟨hlt, h0, hs, hr, h1⟩
    refine ⟨by simpa using hlt, ?_, fun j => ?_, fun i => ?_⟩
    · simpa [columnSums, M, dotProduct, Fin.sum_univ_two] using h0
    · fin_cases j
      · simpa [fractionTurnover_M] using hs
      · simpa [fractionTurnover_M] using hr
    · fin_cases i <;> simp <;> linarith

private theorem mem_domain_iff (f : Fin 2 → ℝ) :
    f ∈ F.2.2.2.2.1 ↔ f 1 < f 0 ∧ f 0 + f 1 * (1 + 1 / (f 0 - f 1)) ≠ 0 := by
  rw [domain_eq, turnover_eq]
  simp [D, mulVec_M, fractionTurnover_M, dotProduct, Fin.sum_univ_two]

/-! ### Tests -/

-- The state with growth rate `1/5`, concentrations `(1/2, 1/2)`, protein concentrations
-- `(1/5, 3/10)` and fluxes `(1/5, 1/10)` is a balanced growth state.
example : F.1 (1 / 5) ![1 / 2, 1 / 2] ![1 / 5, 3 / 10] ![1 / 5, 1 / 10] := by
  rw [state_eq]
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, fun i => ?_, fun j => ?_⟩
  · show (0 : ℝ) < ![1 / 2, 1 / 2] 0
    norm_num
  · rw [mulVec_M]
    ext i
    fin_cases i <;> norm_num
  · ext j
    fin_cases j <;> norm_num [τ]
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · fin_cases i <;> norm_num
  · fin_cases j <;> norm_num

-- Its biomass fractions are its concentrations (the density is `1`), and its flux fractions
-- are `(1, 1/2)`.
example : F.2.1 ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2] := by
  rw [biomass_eq]
  ext i
  simp [biomassFractions]

example : F.2.2.1 (1 / 5) ![1 / 5, 1 / 10] = ![1, 1 / 2] := by
  rw [flux_eq]
  ext j
  fin_cases j <;> norm_num [fluxFractions]

-- The turnover times at these flux fractions are those of the state's concentrations.
example : F.2.2.2.1 ![1, 1 / 2] = τ ![1 / 2, 1 / 2] () := by
  rw [turnover_eq, fractionTurnover_M]
  ext j
  fin_cases j <;> norm_num [τ]

private theorem half_mem_feasible : ![1, 1 / 2] ∈ F.2.2.2.2.2.2.1 := by
  rw [feasible_eq, mem_feasible_iff]
  norm_num

private theorem half_mem_domain : ![1, 1 / 2] ∈ F.2.2.2.2.1 := by
  rw [mem_domain_iff]
  norm_num

-- The growth function at these flux fractions is the state's growth rate.
private theorem growth_half : F.2.2.2.2.2.1 ![1, 1 / 2] = 1 / 5 := by
  rw [growth_eq _ half_mem_domain, growthFunction_M]
  norm_num

-- The flux fractions `(1, 1/2)` maximize growth.
example : F.2.2.2.2.2.2.2.1 ![1, 1 / 2] := by
  rw [maximizer_iff]
  refine ⟨⟨half_mem_feasible, half_mem_domain⟩, isMaxOn_iff.2 fun g hg => ?_⟩
  rw [growth_half, growth_eq _ hg.2, growthFunction_M]
  obtain ⟨hlt, h0, -, hr, -⟩ := (mem_feasible_iff g).1 (feasible_eq ▸ hg.1)
  rw [h0] at hlt hr ⊢
  have ht : 0 < 1 - g 1 := by linarith
  have hg1 : 0 ≤ g 1 := by
    have : 0 < 1 + 1 / (1 - g 1) := by positivity
    exact nonneg_of_mul_nonneg_left hr this
  have hden : 0 < 1 + g 1 * (1 + 1 / (1 - g 1)) := by positivity
  rw [div_le_iff₀ hden]
  field_simp
  nlinarith [sq_nonneg (1 - 2 * g 1)]

-- The flux fractions `(1, 1/4)` are feasible but do not maximize growth: their growth rate is
-- `3/19 < 1/5`.
example : ![1, 1 / 4] ∈ F.2.2.2.2.2.2.1 ∧ ¬ F.2.2.2.2.2.2.2.1 ![1, 1 / 4] := by
  refine ⟨by rw [feasible_eq, mem_feasible_iff]; norm_num, fun h => ?_⟩
  have hdom : ![1, 1 / 4] ∈ F.2.2.2.2.1 := by
    rw [mem_domain_iff]
    norm_num
  have := isMaxOn_iff.1 ((maximizer_iff _).1 h).2 _ ⟨half_mem_feasible, half_mem_domain⟩
  rw [growth_half, growth_eq _ hdom, growthFunction_M] at this
  norm_num at this

/-! ### Data the hypotheses exclude -/

-- At density `0` the biomass fractions vanish, and the growth domain is empty, so no flux
-- fractions maximize growth.
example (c : Fin 2 → ℝ) : (fluxFractionFormulation M τ D 1 1 0 ()).2.1 c = 0 := by
  rw [(fluxFractionFormulation M τ D 1 1 0 ()).2.2.2.2.2.2.2.2.2.1]
  ext i
  simp [biomassFractions]

example (f : Fin 2 → ℝ) : ¬ (fluxFractionFormulation M τ D 1 1 0 ()).2.2.2.2.2.2.2.1 f := by
  obtain ⟨-, -, -, -, hdom, -, -, hmax⟩ := (fluxFractionFormulation M τ D 1 1 0 ()).2.2.2.2.2.2.2.2
  intro h
  have hf := ((hmax f).1 h).1.2
  rw [hdom] at hf
  simp [D] at hf

end DomainsTest.Biology.FluxFractionGrowthBalance
