/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeTotalRateStrictAnti

/-!
# Tests for strict decrease of total coalescence rates

A five-leaf history has rates `4, 3, 1, 0` in a finite epoch. The theorem supplies
adjacent and nonadjacent comparisons, including a nonzero starting prefix, a positive
final rate, and the zero-length stretch.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), the distinct-rates condition used in Theorem 3 (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeTotalRateStrictAnti

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree Finset

private def species : DatedTree 5 where
  history
    | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 5)
    | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 4)
    | ⟨2, _⟩ => (⟨{1, 2}, by decide⟩ : LineagePair 3)
    | ⟨3, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  age i := (i.val : ℝ) + 1
  increasing := by
    intro i j hij
    simpa [add_comm] using add_lt_add_right
      (Nat.cast_lt.mpr hij : (i.val : ℝ) < j.val) (1 : ℝ)
  nonneg := fun i => add_nonneg (Nat.cast_nonneg i.val) zero_le_one

private def gene : RankedHistory 5
  | ⟨0, _⟩ => (⟨{3, 4}, by decide⟩ : LineagePair 5)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 4)
  | ⟨2, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 3)
  | ⟨3, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)

private abbrev populations := (epoch species (2 : Fin 3)).1

private theorem full_stretch :
    StrictAnti fun j : Fin 4 => totalRate populations gene j.val := by
  simpa using totalRate_strictAnti species gene (2 : Fin 3) 0 3 (by decide) (by decide +kernel)

example : totalRate populations gene 0 = 4 ∧ totalRate populations gene 1 = 3 ∧
    totalRate populations gene 2 = 1 ∧ totalRate populations gene 3 = 0 := by
  decide +kernel

example : totalRate populations gene 1 < totalRate populations gene 0 :=
  full_stretch (show (0 : Fin 4) < 1 by decide)

example : totalRate populations gene 2 < totalRate populations gene 1 :=
  full_stretch (show (1 : Fin 4) < 2 by decide)

example : totalRate populations gene 3 < totalRate populations gene 0 :=
  full_stretch (show (0 : Fin 4) < 3 by decide)

example : totalRate populations gene 3 < totalRate populations gene 1 := by
  have h := totalRate_strictAnti species gene (2 : Fin 3) 1 2 (by decide) (by decide +kernel)
  exact h (show (0 : Fin 3) < 2 by decide)

example : totalRate populations gene 2 < totalRate populations gene 0 ∧
    0 < totalRate populations gene 2 := by
  have h := totalRate_strictAnti species gene (2 : Fin 3) 0 2 (by decide) (by decide +kernel)
  exact ⟨h (show (0 : Fin 3) < 2 by decide), by decide +kernel⟩

example : StrictAnti fun j : Fin 1 => totalRate populations gene (1 + j.val) :=
  totalRate_strictAnti species gene (2 : Fin 3) 1 0 (by decide) (by decide +kernel)

example : fits populations gene 4 = false := by decide +kernel

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeTotalRateStrictAnti
