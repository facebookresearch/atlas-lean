/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DarwinianTraitDynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the Darwinian population model

Each check applies `Model.equilibria_and_informationIndex` to a model with `w = c₀ = κ = σ = 1`
and `u = 0`, for which `ξ₁ = 1 + 2 ln b₀`: `b₀ = e⁻¹` (`ξ₁ = -1 < 0`), `b₀ = e^{-1/2}`
(`ξ₁ = 0`), `b₀ = 1` (the corrected case), `b₀ = e^{-1/4}` (`ξ₁ = 1/2 > 0`, `b₀ < 1`) and
`b₀ = e` (`ξ₁ = 3`, `b₀ > 1`). The multi-trait checks cover `n = 0` and a two-trait model with
a negative sensitivity. -/

open Domains.Biology.Ecology.DarwinianTraitDynamics Real

namespace DarwinianTraitDynamicsTest

/-- The model with `w = c₀ = κ = σ = 1`, `u = 0` and maximal birth rate `b₀`; a non-vacuity
witness for `Model`. -/
private noncomputable def unitModel (b₀ : ℝ) : Model := ⟨b₀, 1, 1, 1, 0, 1⟩

-- `ξ₁ < 0` (`b₀ = e⁻¹`): no nontrivial equilibrium.
example : (unitModel (exp (-1))).nontrivialEquilibria = ∅ := by
  obtain ⟨⟨-, h, -⟩, -, -⟩ := Model.equilibria_and_informationIndex (unitModel (exp (-1)))
    (exp_pos _) one_pos one_pos one_pos one_ne_zero
  apply h
  simp only [unitModel, log_exp]
  norm_num

-- `ξ₁ = 0` (`b₀ = e^{-1/2}`): exactly one nontrivial equilibrium, at `θ = -1`, with `x < 0`.
example : (unitModel (exp (-1 / 2))).nontrivialEquilibria.ncard = 1 ∧
    ∀ p ∈ (unitModel (exp (-1 / 2))).nontrivialEquilibria, p.2 = -1 ∧ p.1 < 0 := by
  obtain ⟨⟨-, -, h, -, -, -, -, -, hneg, -, -⟩, -, -⟩ :=
    Model.equilibria_and_informationIndex (unitModel (exp (-1 / 2))) (exp_pos _) one_pos one_pos
      one_pos one_ne_zero
  have hξ : 1 / (unitModel (exp (-1 / 2))).κ ^ 2 +
      2 * (unitModel (exp (-1 / 2))).w ^ 2 * Real.log (unitModel (exp (-1 / 2))).b₀ = 0 := by
    simp only [unitModel, log_exp]
    norm_num
  obtain ⟨hset, hcard⟩ := h hξ
  refine ⟨hcard, fun p hp => ⟨?_, hneg hξ p hp⟩⟩
  rw [hset, Set.mem_singleton_iff] at hp
  rw [hp]
  simp [unitModel]

-- `b₀ = 1`: `θ₊ = 0` is excluded, so there is exactly one nontrivial equilibrium, at
-- `θ₋ = -2`, and none with `x > 0`.
example : (unitModel 1).nontrivialEquilibria.ncard = 1 ∧
    (∀ p ∈ (unitModel 1).nontrivialEquilibria, p.2 = -2) ∧
    ¬∃ p ∈ (unitModel 1).nontrivialEquilibria, 0 < p.1 := by
  obtain ⟨⟨-, -, -, -, h, -, -, -, -, hpos, -⟩, -, -⟩ :=
    Model.equilibria_and_informationIndex (unitModel 1) one_pos one_pos one_pos one_pos
      one_ne_zero
  obtain ⟨-, -, -, hm, hset, hcard⟩ := h rfl
  refine ⟨hcard, fun p hp => ?_, fun hex => lt_irrefl (1 : ℝ) (hpos.1 hex)⟩
  rw [hset, Set.mem_singleton_iff] at hp
  rw [hp]
  simpa [unitModel] using hm

-- `ξ₁ = 1/2 > 0` and `b₀ = e^{-1/4} ≠ 1`: exactly two nontrivial equilibria, neither with
-- `x > 0`, as `b₀ < 1`.
example : (unitModel (exp (-1 / 4))).nontrivialEquilibria.ncard = 2 ∧
    ¬∃ p ∈ (unitModel (exp (-1 / 4))).nontrivialEquilibria, 0 < p.1 := by
  obtain ⟨⟨-, -, -, h, -, -, -, -, -, hpos, -⟩, -, -⟩ :=
    Model.equilibria_and_informationIndex (unitModel (exp (-1 / 4))) (exp_pos _) one_pos one_pos
      one_pos one_ne_zero
  have hξ : 0 < 1 / (unitModel (exp (-1 / 4))).κ ^ 2 +
      2 * (unitModel (exp (-1 / 4))).w ^ 2 * Real.log (unitModel (exp (-1 / 4))).b₀ := by
    simp only [unitModel, log_exp]
    norm_num
  have hlt : exp (-1 / 4) < 1 := exp_lt_one_iff.mpr (by norm_num)
  refine ⟨(h hξ hlt.ne).2.2, fun hex => ?_⟩
  exact absurd (hpos.1 hex) hlt.not_gt

-- `ξ₁ = 3` and `b₀ = e > 1`: exactly two nontrivial equilibria, one of them with `x > 0`.
example : (unitModel (exp 1)).nontrivialEquilibria.ncard = 2 ∧
    ∃ p ∈ (unitModel (exp 1)).nontrivialEquilibria, 0 < p.1 := by
  obtain ⟨⟨-, -, -, h, -, -, -, -, -, hpos, -⟩, -, -⟩ :=
    Model.equilibria_and_informationIndex (unitModel (exp 1)) (exp_pos _) one_pos one_pos one_pos
      one_ne_zero
  have hξ : 0 < 1 / (unitModel (exp 1)).κ ^ 2 +
      2 * (unitModel (exp 1)).w ^ 2 * Real.log (unitModel (exp 1)).b₀ := by
    simp only [unitModel, log_exp]
    norm_num
  have hb1 : 1 < exp 1 := one_lt_exp_iff.mpr one_pos
  exact ⟨(h hξ hb1.ne').2.2, hpos.2 hb1⟩

-- A nontrivial equilibrium has `G = 1`.
example (p : ℝ × ℝ) (hp : p ∈ (unitModel (exp 1)).nontrivialEquilibria) :
    (unitModel (exp 1)).fitness p.1 p.2 = 1 := by
  obtain ⟨⟨h, -⟩, -, -⟩ := Model.equilibria_and_informationIndex (unitModel (exp 1))
    (exp_pos _) one_pos one_pos one_pos one_ne_zero
  exact ((h p.1 p.2).1 hp).2.1

-- For `b₀ = 2`, the information index is maximal at `w²κ = 1`, with value `1 + 2 e^{1/2}`; the
-- Fisher information of the normalized density is `κ² = 1`; and `∫₀^∞ G(x, 0) dx = Γ_u(0)`.
example : (∀ θ, (unitModel 2).informationIndex θ ≤ (unitModel 2).informationIndex 1) ∧
    (unitModel 2).informationIndex 1 = 1 + 2 * exp (1 / 2) ∧
    MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
      (MeasureTheory.volume.restrict (Set.Ioi 0))
      (fun θ x => (unitModel 2).competition θ * exp (-((unitModel 2).competition θ * x))) 0 = 1 ∧
    ∫ x in Set.Ioi 0, (unitModel 2).fitness x 0 = (unitModel 2).birthCompetitionRatio 0 := by
  obtain ⟨-, ⟨-, -, hint, -, -, -, hFI, -, -, -, hle, -, hmax⟩, -⟩ :=
    Model.equilibria_and_informationIndex (unitModel 2) two_pos one_pos one_pos one_pos
      one_ne_zero
  refine ⟨?_, ?_, ?_, hint 0⟩
  · simpa [unitModel] using hle
  · have h1 : (1 : ℝ) = (unitModel 2).w ^ 2 * (unitModel 2).κ := by simp [unitModel]
    rw [h1, hmax]
    simp only [unitModel]
    norm_num
  · simpa [unitModel] using hFI 0

/-- A two-trait model with a negative sensitivity; a non-vacuity witness for
`MultiTraitModel`. -/
private noncomputable def twoTraits : MultiTraitModel 2 :=
  ⟨3, 1 / 2, ![1, 2], ![1, -3], ![0, 1]⟩

-- The index matrix is positive definite for `twoTraits` (`b₀ = 3`, `c₀ = 1/2`, `w = (1, 2)`),
-- and for every model with no traits (`n = 0`) and `b₀, c₀ > 0`.
example : (twoTraits.indexMatrix ![5, -1]).PosDef := by
  obtain ⟨-, -, h⟩ := Model.equilibria_and_informationIndex (unitModel 1) one_pos one_pos one_pos
    one_pos one_ne_zero
  refine h 2 twoTraits (by norm_num [twoTraits]) (by norm_num [twoTraits]) (fun i => ?_) _
  fin_cases i <;> norm_num [twoTraits]

example (N : MultiTraitModel 0) (Θ : Fin 0 → ℝ) (hb₀ : 0 < N.b₀) (hc₀ : 0 < N.c₀) :
    (N.indexMatrix Θ).PosDef := by
  obtain ⟨-, -, h⟩ := Model.equilibria_and_informationIndex (unitModel 1) one_pos one_pos one_pos
    one_pos one_ne_zero
  exact h 0 N hb₀ hc₀ (fun i => i.elim0) Θ

end DarwinianTraitDynamicsTest
