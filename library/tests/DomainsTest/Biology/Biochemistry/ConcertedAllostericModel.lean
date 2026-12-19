/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.ConcertedAllostericModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the concerted allosteric model
-/

namespace DomainsTest.Biology.Biochemistry.ConcertedAllostericModel

open Domains.Biology.Biochemistry.ConcertedAllostericModel
open scoped NNReal

private noncomputable def oneSiteWeight (x : ℝ≥0) (relaxed : Bool) (I : Finset (Fin 1)) : ℝ :=
  (if relaxed then (x : ℝ) else (1 / 2 : ℝ) * x) ^ I.card

private noncomputable def oneSiteSpeciesWeight (x : ℝ≥0) (relaxed : Bool) (i : Fin 2) : ℝ :=
  (if relaxed then (x : ℝ) else (1 / 2 : ℝ) * x) ^ i.val

private noncomputable def oneSitePartition (x : ℝ≥0) : ℝ :=
  (1 + (x : ℝ)) + (1 + (1 / 2 : ℝ) * x)

private noncomputable def oneSiteRelaxedFraction (x : ℝ≥0) : ℝ :=
  (1 + (x : ℝ)) / oneSitePartition x

private noncomputable def oneSiteSaturation (x : ℝ≥0) : ℝ :=
  ((x : ℝ) + (1 / 2 : ℝ) * x) / oneSitePartition x

-- All concentrations, with $K_R=1$, $K_T=2$, and equal unliganded free energies.
example : IsConcertedMWCModel 1 1 1 2 1 0 0
    oneSiteWeight oneSiteSpeciesWeight oneSitePartition oneSiteRelaxedFraction oneSiteSaturation := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp, ?_⟩
  intro x
  refine ⟨fun I ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · simp [oneSiteWeight]
  · fin_cases i <;> simp [oneSiteSpeciesWeight]
  · simp [oneSitePartition]
  · simp [oneSiteRelaxedFraction, oneSitePartition]
  · simp [oneSiteSaturation, oneSitePartition]

-- At zero ligand, the unliganded weights are still nonzero, but saturation is zero.
example : oneSiteWeight 0 true ∅ = 1 ∧ oneSiteWeight 0 false ∅ = 1 ∧
    oneSiteRelaxedFraction 0 = 1 / 2 ∧ oneSiteSaturation 0 = 0 := by
  norm_num [oneSiteWeight, oneSiteRelaxedFraction, oneSiteSaturation, oneSitePartition]

-- At two sites with $c=2$ and $\alpha=1$, the binomial factor contributes to the
-- one-ligand species, and the two normalized observables have different numerators.
example (w : ℝ≥0 → Bool → Finset (Fin 2) → ℝ) (wCount : ℝ≥0 → Bool → Fin 3 → ℝ)
    (z p y : ℝ≥0 → ℝ) (h : IsConcertedMWCModel 2 1 2 1 1 0 0 w wCount z p y) :
    wCount 2 false 1 = 4 ∧ z 2 = 13 ∧ p 2 = 4 / 13 ∧ y 2 = 8 / 13 := by
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  obtain ⟨_, hCount, hz, hp, hy⟩ := h 2
  have hCount₁ := (hCount 1).2
  norm_num at hCount₁ hz hp hy ⊢
  exact ⟨hCount₁, hz, hp, hy⟩

-- Zero sites is not in the model's domain.
example (w : ℝ≥0 → Bool → Finset (Fin 0) → ℝ) (wCount : ℝ≥0 → Bool → Fin 1 → ℝ)
    (z p y : ℝ≥0 → ℝ) : ¬IsConcertedMWCModel 0 1 1 2 1 0 0 w wCount z p y := by
  intro h
  exact Nat.not_succ_le_zero 0 h.1

end DomainsTest.Biology.Biochemistry.ConcertedAllostericModel
