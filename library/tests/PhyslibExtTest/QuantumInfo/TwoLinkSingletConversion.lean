/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.TwoLinkSingletConversion

noncomputable section

open TwoLinkSwapping Complex
open scoped Fin.CommRing

namespace TwoLinkSwappingExamples

local notation "Q" => Fin 2

-- Two maximally entangled links work with certainty, using actual allowed filters.
example : ∃ z : Q × Q → ℂ,
    (∀ k, LeftSuccess (endpointBranch (1 / 2) (1 / 2) (bellVector k)) (z k)) ∧
      successProbability z = 1 := by
  obtain ⟨_, z, ok, hz⟩ := bell_attainment
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨z, ok, by simpa using hz⟩

-- The second link here is the bottleneck. The optimal probability is one half.
example : ∃ z : Q × Q → ℂ,
    (∀ k, LeftSuccess (endpointBranch (1 / 2) (1 / 4) (bellVector k)) (z k)) ∧
      successProbability z = 1 / 2 := by
  obtain ⟨_, z, ok, hz⟩ := bell_attainment
    (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨z, ok, by norm_num at hz ⊢; exact hz⟩

-- A product link permits no success, regardless of the middle POVM and choice of endpoint.
example {ι : Type} [Fintype ι] (f : ι → Q × Q → ℂ) (hf : RankOnePOVM f)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2)) (z : ι → ℂ)
    (hz : ∀ k, FilterSuccess (endpointBranch 0 q (f k)) (z k)) : successProbability z = 0 := by
  have upper := two_link_upper_bound hf (p := 0) (by norm_num) hq z hz
  rw [min_eq_left hq.1, mul_zero] at upper
  exact le_antisymm upper (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by norm_num) (normSq_nonneg _))

-- These two unequal branch contributions must not be averaged with uniform weights a second time.
example (sign : Q) :
    2 * smallerWeight (endpointBranch (1 / 4) (1 / 4) (bellVector (0, sign))) = 1 / 16 ∧
      2 * smallerWeight (endpointBranch (1 / 4) (1 / 4) (bellVector (1, sign))) = 3 / 16 := by
  have h : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by norm_num
  rw [bell_smaller_weight h h, bell_smaller_weight h h]
  norm_num [bellWeight, linkWeight]

-- For the same two perfect links, the product measurement has zero success instead of one.
example : RankOnePOVM coordinateVector ∧
    ∀ z : Q × Q → ℂ,
      (∀ k, FilterSuccess (endpointBranch (1 / 2) (1 / 2) (coordinateVector k)) (z k)) →
      successProbability z < 1 := by
  obtain ⟨hm, hz⟩ := coordinate_measurement_zero (1 / 2) (1 / 2)
  exact ⟨hm, fun z h ↦ (hz z h).trans_lt zero_lt_one⟩

end TwoLinkSwappingExamples
