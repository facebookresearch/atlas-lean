/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NegativeBinomialUnderCounting

/-!
# Tests for the under-counting of negative-binomial offspring counts

Geometric offspring (`k = 1`) with mean `2` loses half its cases to mean `1`; with mean `1`
(`π₀ = 1/2`) and `p_z = 1/2` the retained value has `P(Y' = 0) = 1/3`, and its law is no negative
binomial law with dispersion `1`; with mean `0` zero replacement changes nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval
open MathlibExt.Biology.Epidemiology.Superspreading

namespace DomainsTest.Biology.Epidemiology.NegativeBinomialUnderCounting

open Domains.Biology.Epidemiology.NegativeBinomialUnderCounting

-- Probability `1/2`.
noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- Part 1: missing each case with probability `1/2` halves the mean `2`.
example : (nbOffspring 2 1 ⊗ₘ binomialKernel half).map (fun x => x.1 - x.2) = nbOffspring 1 1 := by
  obtain ⟨h1, -, -, -, -⟩ := uniformUnderCounting_and_zeroReplacement_nbOffspring (m := 2)
    (k := 1) (by norm_num) one_pos half half (by norm_num [half])
  rw [h1]
  norm_num [half]

-- Geometric offspring with mean `1`: `π₀ = 1/2`.
example : nbPmf 1 1 0 = 1 / 2 := by
  norm_num [nbPmf]

-- Part 2: with `p_z = 1/2`, `P(Y' = 0) = (1/2)(1/2) / (1 - 1/4) = 1/3`.
example : (zeroReplacement half (nbOffspring 1 1)).real {0} = 1 / 3 := by
  obtain ⟨-, h2, -, -, -⟩ := uniformUnderCounting_and_zeroReplacement_nbOffspring (m := 1)
    (k := 1) zero_le_one one_pos half half (by norm_num [half])
  rw [h2]
  norm_num [nbPmf, half]

-- Part 3 at `x = 1`: `P(Y' = 1) = (1/4) / (3/4) = 1/3`.
example : (zeroReplacement half (nbOffspring 1 1)).real {1} = 1 / 3 := by
  obtain ⟨-, -, h3, -, -⟩ := uniformUnderCounting_and_zeroReplacement_nbOffspring (m := 1)
    (k := 1) zero_le_one one_pos half half (by norm_num [half])
  rw [h3 1 le_rfl]
  norm_num [nbPmf, half, Ring.choose_one_right]

-- Part 4: no negative binomial law with dispersion `1` is the law of the retained value.
example (m' : ℝ) (hm' : 0 ≤ m') : zeroReplacement half (nbOffspring 1 1) ≠ nbOffspring m' 1 := by
  obtain ⟨-, -, -, h4, -⟩ := uniformUnderCounting_and_zeroReplacement_nbOffspring (m := 1)
    (k := 1) zero_le_one one_pos half half (by norm_num [half])
  exact h4 one_pos (by norm_num [half]) m' hm'

-- Part 5: with mean `0` zero replacement changes nothing.
example : zeroReplacement half (nbOffspring 0 1) = nbOffspring 0 1 := by
  obtain ⟨-, -, -, -, h5⟩ := uniformUnderCounting_and_zeroReplacement_nbOffspring (m := 0)
    (k := 1) le_rfl one_pos half half (by norm_num [half])
  exact h5 rfl

end DomainsTest.Biology.Epidemiology.NegativeBinomialUnderCounting
