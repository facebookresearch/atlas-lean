/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq
import Mathlib.Tactic.NormNum

public section

/-!
# Tests for epistasis generating linkage disequilibrium

From uniform haplotype frequencies (linkage equilibrium), additive fitnesses `3, 2, 2, 1` create
negative disequilibrium `-1/64`, and the theorem's additive clause predicts its sign;
multiplicative fitnesses `4, 2, 2, 1` keep linkage equilibrium; and when a locus is monomorphic,
even additive fitnesses keep it.
-/

namespace Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq.Tests

open MathlibExt.Biology.PopulationGenetics.Linkage MathlibExt.Biology.PopulationGenetics.Selection
open Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq

/-- Uniform haplotype frequencies: both allele frequencies are `1/2` and `D = 0`. -/
private noncomputable def unif : Bool × Bool → ℝ := fun _ ↦ 1 / 4

/-- Additive fitnesses `w_AB = 1 + s + t`, `w_Ab = 1 + s`, `w_aB = 1 + t`, `w_ab = 1` with
`s = t = 1`. -/
private def additive : Bool × Bool → ℝ
  | (true, true) => 3
  | (true, false) => 2
  | (false, true) => 2
  | (false, false) => 1

/-- Multiplicative fitnesses `(1 + s)(1 + t)`, `1 + s`, `1 + t`, `1` with `s = t = 1`. -/
private def multiplicative : Bool × Bool → ℝ
  | (true, true) => 4
  | (true, false) => 2
  | (false, true) => 2
  | (false, false) => 1

/-- A population monomorphic for `A`: frequencies `1/2` of `AB` and `Ab`. -/
private noncomputable def monoA : Bool × Bool → ℝ
  | (true, _) => 1 / 2
  | (false, _) => 0

example : linkageDiseq (select unif additive) = -1 / 64 := by
  norm_num [linkageDiseq, select, meanFitness, unif, additive, Fintype.sum_prod_type]

example : linkageDiseq (select unif additive) < 0 := by
  have h := (linkageDiseq_select_epistasis unif additive (fun _ ↦ by norm_num [unif])
    (by norm_num [unif, Fintype.sum_prod_type]) (fun g ↦ by
      rcases g with ⟨_ | _, _ | _⟩ <;> norm_num [additive])).2.2.2.2 1 1 (-1 / 4)
    (by norm_num [additive]) (by norm_num [additive]) (by norm_num [additive])
    (by norm_num [additive]) (by norm_num [additive])
  exact (h.2 (by norm_num)).2 (by norm_num [linkageDiseq, unif])
    (by norm_num [alleleFreqFst, unif]) (by norm_num [alleleFreqFst, unif])
    (by norm_num [alleleFreqSnd, unif]) (by norm_num [alleleFreqSnd, unif])

example : linkageDiseq (select unif multiplicative) = 0 := by
  norm_num [linkageDiseq, select, meanFitness, unif, multiplicative, Fintype.sum_prod_type]

example : linkageDiseq (select monoA additive) = 0 := by
  norm_num [linkageDiseq, select, meanFitness, monoA, additive, Fintype.sum_prod_type]

end Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq.Tests
