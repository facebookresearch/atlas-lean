/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussKuzminStringFrequency

/-! # The limiting frequency of the continued-fraction digit one -/

open MetaMathlibExt MeasureTheory Filter Topology

example : ∀ᵐ x : ℝ, Tendsto (fun N : ℕ ↦
    (((Finset.range N).filter (fun i ↦ (GenContFract.of x).partDens.get? i = some 1)).card : ℝ) / N)
    atTop (𝓝 (gaussKuzminMass [1])) := by
  filter_upwards [gaussKuzmin_string_frequency] with x hx
  have one_digit (i : ℕ) :
      (∀ j (hj : j < ([1] : List ℕ).length), (GenContFract.of x).partDens.get? (i + j) =
        some (([1] : List ℕ)[j] : ℝ)) ↔ (GenContFract.of x).partDens.get? i = some 1 := by
    constructor
    · intro h
      simpa using h 0 (by decide)
    · intro h j hj
      have hj₀ : j = 0 := Nat.lt_one_iff.mp hj
      subst j
      simpa using h
  simpa only [one_digit] using hx [1] (by simp)

-- For the empty word every index matches, and the eventual ratio N/N is one.
example : gaussKuzminMass [] = 1 := by
  obtain ⟨x, hx⟩ := gaussKuzmin_string_frequency.exists
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) / n) atTop (𝓝 (gaussKuzminMass [])) := by
    simpa using hx [] (by simp)
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_self (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).symm
