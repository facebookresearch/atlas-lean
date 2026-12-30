/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ExcessDriverMutations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for excess driver mutations from dN/dS
-/

namespace DomainsTest.Biology.CancerGenomics.ExcessDriverMutations

open Domains.Biology.CancerGenomics.PoissonDNdS
open Domains.Biology.CancerGenomics.ExcessDriverMutations

-- With `ω̂_k = 2`, half of the observed mutations of impact `k` are drivers.
example {ι : Type*} [Fintype ι] {i₀ : ι} {L n : ι × Impact → ℕ} (hn : Compatible L n)
    {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ) (k : Impact) (h2 : θ.ω k = 2) :
    (∑ i, (n (i, k) : ℝ)) - neutralExpected L θ k = 1 / 2 * (∑ i, (n (i, k) : ℝ)) := by
  have h := ((excess_driver_mutations hn hmax k).1 (by rw [h2]; norm_num)).1
  rw [h, h2]
  norm_num

-- With `ω̂_k = 4` and some observed mutations, three quarters of them are drivers.
example {ι : Type*} [Fintype ι] {i₀ : ι} {L n : ι × Impact → ℕ} (hn : Compatible L n)
    {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ) (k : Impact) (h4 : θ.ω k = 4)
    (hpos : 0 < ∑ i, (n (i, k) : ℝ)) :
    ((∑ i, (n (i, k) : ℝ)) - neutralExpected L θ k) / (∑ i, (n (i, k) : ℝ)) = 3 / 4 := by
  have h := ((excess_driver_mutations hn hmax k).1 (by rw [h4]; norm_num)).2 hpos.ne'
  rw [h, h4]
  norm_num

-- Two samples with burdens `1` and `3` and ratios `1` and `5`: the cohort-level ratio is
-- `(1 * 1 + 3 * 5) / (1 + 3) = 4`.
example {ι : Type*} [Fintype ι] {i₀ : ι} {L n : ι × Impact → ℕ} (hn : Compatible L n)
    {θ : Params ι i₀} (hmax : IsMaxOn (logLik L n) Set.univ θ) (k : Impact)
    (hE : neutralExpected L θ k = 4) (hobs : ∑ i, (n (i, k) : ℝ) = 16) : θ.ω k = 4 := by
  have h := (excess_driver_mutations hn hmax k).2 2 ![1, 3] ![1, 5]
    (by intro j; fin_cases j <;> norm_num) (by intro j; fin_cases j <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num) (by rw [hE]; simp [Fin.sum_univ_two]; norm_num)
    (by rw [hobs]; simp [Fin.sum_univ_two]; norm_num)
  rw [h]
  simp [Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.CancerGenomics.ExcessDriverMutations
