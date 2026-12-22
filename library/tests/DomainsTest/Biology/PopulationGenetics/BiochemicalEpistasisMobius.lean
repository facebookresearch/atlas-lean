/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.BiochemicalEpistasisMobius
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Tests for Möbius inversion of biochemical epistasis coefficients

On two mutations with the phenotype `y₂ s = |s|^2 + 1` (so `y₂ ∅ = 1`, `y₂ {0} = y₂ {1} = 2`
and `y₂ {0, 1} = 5`, with pairwise epistasis `5 - 2 - 2 + 1 = 2 ≠ 0`), the full-order model
reproduces the phenotype, the exact coefficients are unique, the pairwise coefficient is the
usual epistasis, and no order-`1` model is exact while the order-`2` model is. On the additive
phenotype `y₁ s = |s|`, the order-`2` Möbius coefficient vanishes, so an order-`1` model fits it
exactly.

Source: A. Moulana, T. Dupic, A. M. Phillips et al., "Compensatory epistasis maintains ACE2
affinity in SARS-CoV-2 Omicron BA.1", Nature Communications 13 (2022), Methods "Epistasis
analysis", Eqs. (8)–(9), https://doi.org/10.1038/s41467-022-34506-z.
-/

@[expose] public section

open WantedExt.Biology.BiochemicalEpistasisMobiusWanted
open Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

namespace DomainsTest.Biology.PopulationGenetics.BiochemicalEpistasisMobius

/-- A concrete two-mutation phenotype, `y₂ s = |s|^2 + 1`. -/
def y₂ : Variant 2 → ℝ := fun s => (s.card : ℝ) ^ 2 + 1

/-- `y₂ ∅ = 1`. -/
private theorem y₂_empty : y₂ ∅ = 1 := by
  simp only [y₂, Finset.card_empty]
  norm_num

/-- `y₂ {0} = 2`. -/
private theorem y₂_single_zero : y₂ {(0 : Fin 2)} = 2 := by
  simp only [y₂, Finset.card_singleton]
  norm_num

/-- `y₂ {1} = 2`. -/
private theorem y₂_single_one : y₂ {(1 : Fin 2)} = 2 := by
  simp only [y₂, Finset.card_singleton]
  norm_num

/-- `y₂ {0, 1} = 5`. -/
private theorem y₂_pair : y₂ {(0 : Fin 2), 1} = 5 := by
  simp only [y₂, show (({(0 : Fin 2), 1} : Finset (Fin 2))).card = 2 from by decide]
  norm_num

/-- The pairwise Möbius coefficient of `y₂` is the usual epistasis `5 - 2 - 2 + 1 = 2`. -/
private theorem y₂_mobius_pair :
    epistasisCoefficients 2 y₂ {(0 : Fin 2), 1} = 2 := by
  have hpair := (biochemicalEpistasis_mobiusInversion 2 y₂).2.2.1 0 1 (by decide)
  rw [hpair, y₂_pair, y₂_single_zero, y₂_single_one, y₂_empty]
  norm_num

/-- The full-order model with Möbius coefficients reproduces `y₂ {0, 1} = 5`. -/
example : interactionValue 2 2 (epistasisCoefficients 2 y₂) {(0 : Fin 2), 1} = 5 := by
  have hfit := (biochemicalEpistasis_mobiusInversion 2 y₂).1 {(0 : Fin 2), 1}
  rw [y₂_pair] at hfit
  exact hfit.symm

/-- Any exact order-`2` coefficients for `y₂` agree with the Möbius value `2` on `{0, 1}`. -/
example (β : Variant 2 → ℝ) (hβ : ∀ s, y₂ s = interactionValue 2 2 β s) :
    β {(0 : Fin 2), 1} = 2 := by
  have huniq := (biochemicalEpistasis_mobiusInversion 2 y₂).2.1 β hβ
  rw [huniq, y₂_mobius_pair]

/-- No order-`1` model fits `y₂`, since its order-`2` Möbius coefficient is `2 ≠ 0`. -/
example : ¬ ∃ β : Variant 2 → ℝ, ∀ s, y₂ s = interactionValue 2 1 β s := by
  intro hex
  have hiff := (biochemicalEpistasis_mobiusInversion 2 y₂).2.2.2 1 (by decide)
  have hvan := hiff.mp hex
  have h01 := hvan {(0 : Fin 2), 1} (by decide)
  rw [y₂_mobius_pair] at h01
  norm_num at h01

/-- The order-`2` model fits `y₂`, since no variant has order greater than `2`. -/
example : ∃ β : Variant 2 → ℝ, ∀ s, y₂ s = interactionValue 2 2 β s := by
  have hiff := (biochemicalEpistasis_mobiusInversion 2 y₂).2.2.2 2 (by decide)
  apply hiff.mpr
  intro c hc
  have hle : c.card ≤ 2 := card_finset_fin_le c
  omega

/-- An additive two-mutation phenotype, `y₁ s = |s|`. -/
def y₁ : Variant 2 → ℝ := fun s => (s.card : ℝ)

/-- The order-`2` Möbius coefficient of the additive phenotype `y₁` vanishes on every pair,
since `2 - 1 - 1 + 0 = 0`. -/
private theorem y₁_mobius_pair (x y : Fin 2) (hxy : x ≠ y) :
    epistasisCoefficients 2 y₁ {x, y} = 0 := by
  have hpair := (biochemicalEpistasis_mobiusInversion 2 y₁).2.2.1 x y hxy
  rw [hpair]
  have hmem : x ∉ ({y} : Finset (Fin 2)) := fun h => hxy (Finset.mem_singleton.mp h)
  have h2 : (({x, y} : Finset (Fin 2))).card = 2 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_singleton]
  simp only [y₁, h2, Finset.card_singleton, Finset.card_empty]
  norm_num

/-- An order-`1` model fits the additive phenotype `y₁`, since its order-`2` Möbius
coefficients vanish. -/
example : ∃ β : Variant 2 → ℝ, ∀ s, y₁ s = interactionValue 2 1 β s := by
  have hiff := (biochemicalEpistasis_mobiusInversion 2 y₁).2.2.2 1 (by decide)
  apply hiff.mpr
  intro c hc
  have hle : c.card ≤ 2 := card_finset_fin_le c
  have hcard : c.card = 2 := by omega
  rw [Finset.card_eq_two] at hcard
  obtain ⟨x, y, hxy, rfl⟩ := hcard
  exact y₁_mobius_pair x y hxy

end DomainsTest.Biology.PopulationGenetics.BiochemicalEpistasisMobius
