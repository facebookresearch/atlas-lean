/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral

/-!
# Tests for the interval-mass spectral identity

On three leaves with matching species and gene merger orders, the ordered
waiting-time weight over the single finite epoch is checked against its closed
form in both cases: no prescribed merger and one prescribed merger. The feasible
rates are `1` and `0` with unit duration, so neither case is degenerate.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorem 3 (Eq. 4) (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral

open Domains.Biology.PopulationGenetics.RankedGeneTree
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

/-- A ranked history on three leaves merging lineages `0` and `1` first. -/
private def Gtest : RankedHistory 3 := fun i =>
  ⟨{⟨0, by have := i.isLt; omega⟩, ⟨1, by have := i.isLt; omega⟩},
    Finset.card_pair (fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h))⟩

/-- A dated tree on three leaves with unit divergence ages. -/
private def Stest : DatedTree 3 where
  history := Gtest
  age := fun i => (i.val : ℝ)
  increasing := by intro a b hab; simpa using hab
  nonneg := fun i => Nat.cast_nonneg _

/-- The only finite epoch index on three leaves. -/
private def etest : Fin (3 - 2) := ⟨0, by decide⟩

/-- The total rate before any merger is `1`. -/
private theorem rate_zero : totalRate (epoch Stest etest).1 Gtest 0 = 1 := by decide

/-- The total rate after one merger is `0`. -/
private theorem rate_one : totalRate (epoch Stest etest).1 Gtest 1 = 0 := by decide

/-- The epoch duration is `1`. -/
private theorem epoch_duration : (epoch Stest etest).2 = 1 := by simp [epoch, Stest, etest]

/-- With no prescribed merger the interval weight is plain survival. -/
example : intervalMass (epoch Stest etest).1 Gtest 0 0 (epoch Stest etest).2
    = Real.exp (-1) := by
  rw [intervalMass_eq_spectral Stest Gtest etest 0 0 (by decide) (by decide)]
  simp only [spectral]
  simp only [Nat.zero_add]
  rw [Finset.sum_range_one]
  have hempty : (Finset.range 1).erase 0 = ∅ := by decide
  rw [hempty, Finset.prod_empty, div_one, rate_zero, epoch_duration]
  norm_num

/-- With one prescribed merger the interval weight is `1 - e^{-1}`. -/
example : intervalMass (epoch Stest etest).1 Gtest 0 1 (epoch Stest etest).2
    = 1 - Real.exp (-1) := by
  rw [intervalMass_eq_spectral Stest Gtest etest 0 1 (by decide) (by decide)]
  simp only [spectral]
  simp only [Nat.zero_add]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : (Finset.range (1 + 1)).erase 0 = {1} := by decide
  have e1 : (Finset.range (1 + 1)).erase 1 = {0} := by decide
  rw [e0, e1, Finset.prod_singleton, Finset.prod_singleton, rate_zero, rate_one,
    epoch_duration]
  norm_num [Real.exp_zero]
  ring

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral
