/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorFixedSizeHarmonic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Tests for the harmonic system of the fixed-size tumour spectrum -/

@[expose] public section

open Finset
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

namespace DomainsTest.Biology.CancerGenomics.TumorFixedSizeHarmonic

/-- An explicit solution for `N = 2` and the target `(1, 1)`: every state of `S₂` is a boundary
state, and `h211` is `1` at `(1, 1)` and `0` elsewhere. -/
def h211 : ℕ → ℕ → ℝ := fun ℓ m ↦ if (ℓ, m) = (1, 1) then 1 else 0

example (p : ℝ) : IsFixedSizeHarmonic 2 p 1 1 h211 := by
  refine ⟨fun ℓ m hl hm hlm ↦ by omega, fun ℓ hℓ ↦ ?_, fun m hm ↦ ?_, fun ℓ hl hlN ↦ ?_⟩
  · simp [h211]
  · simp [h211]
  · obtain rfl : ℓ = 1 := by omega
    simp [h211]

-- The explicit solution is the canonical one on `S₂` (uniqueness).
example (p : ℝ) (hp : 0 ≤ p) : absorptionProb 2 p 1 1 1 1 = 1 := by
  have hh : IsFixedSizeHarmonic 2 p 1 1 h211 := by
    refine ⟨fun ℓ m hl hm hlm ↦ by omega, fun ℓ hℓ ↦ ?_, fun m hm ↦ ?_, fun ℓ hl hlN ↦ ?_⟩
    · simp [h211]
    · simp [h211]
    · obtain rfl : ℓ = 1 := by omega
      simp [h211]
  rw [← eq_absorptionProb hp hh (by norm_num)]
  simp [h211]

-- `N = 2`: from `(1, 1)` the chain is already absorbed, at `(1, 1)` and not at `(2, 0)`.
example (p : ℝ) (hp : 0 ≤ p) : absorptionProb 2 p 2 0 1 1 = 0 := by
  simpa using (absorptionProb_spec 2 hp 2 0).diagonal 1 le_rfl le_rfl

-- `N = 2`: one cell dies out before dividing with probability `p / (1 + p)`, `1/3` for `p = 1/2`.
example : absorptionProb 2 (1 / 2) 0 0 1 0 = 1 / 3 := by
  rw [(absorptionProb_spec 2 (by norm_num) 0 0).bottom 1 (by norm_num)]
  norm_num [reachProb]

-- `N = 2`: the fixed-size spectrum sum is `1 - p` at `j = 1` and `0` at `j = 2`, so
-- `E[S₁(τ₂) | τ₂ < ∞] = (w / q₀)(1 - p₀) = w` and `E[S₂(τ₂) | τ₂ < ∞] = 0`.
example (p : ℝ) (hp : 0 ≤ p) : fixedSizeSpectrum 2 p 1 = 1 - p := by
  have h : absorptionProb 2 p 1 1 1 1 = 1 := by
    simpa using (absorptionProb_spec 2 hp 1 1).diagonal 1 le_rfl le_rfl
  simp [fixedSizeSpectrum, h]

example (p : ℝ) (hp : 0 ≤ p) : fixedSizeSpectrum 2 p 2 = 0 := by
  have h : absorptionProb 2 p 2 0 1 1 = 0 := by
    simpa using (absorptionProb_spec 2 hp 2 0).diagonal 1 le_rfl le_rfl
  simp [fixedSizeSpectrum, h]

/-- `N = 3`, target `(2, 1)`: the interior equation at `(1, 1)` gives `h = 1 / (2 (1 + p))`. -/
theorem absorptionProb_three (p : ℝ) (hp : 0 ≤ p) :
    absorptionProb 3 p 2 1 1 1 = 1 / (2 * (1 + p)) := by
  have hs := absorptionProb_spec 3 hp 2 1
  have e := hs.interior 1 1 le_rfl le_rfl (by norm_num)
  have h21 : absorptionProb 3 p 2 1 2 1 = 1 := by simpa using hs.diagonal 2 (by norm_num) le_rfl
  have h12 : absorptionProb 3 p 2 1 1 2 = 0 := by simpa using hs.diagonal 1 le_rfl (by norm_num)
  have h01 : absorptionProb 3 p 2 1 0 1 = 0 := by simpa using hs.left 1 (by norm_num)
  have h10 : absorptionProb 3 p 2 1 1 0 = 0 := by simpa using hs.bottom 1 (by norm_num)
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, h21, h12, h01, h10] at e
  have : (0 : ℝ) < 1 + p := by linarith
  field_simp
  linarith

-- Without death (`p = 0`) this is the Pólya-urn value `1/2`.
example : absorptionProb 3 0 2 1 1 1 = 1 / 2 := by
  rw [absorptionProb_three 0 le_rfl]
  norm_num

-- `p = 0`, `N = 3`, `j = 2`: the fixed-size spectrum sum is `N / (j (j+1)) = 1/2`.
example : fixedSizeSpectrum 3 0 2 = 3 / (2 * (2 + 1)) := by
  have h12 : absorptionProb 3 0 2 1 1 2 = 0 := by
    simpa using (absorptionProb_spec 3 le_rfl 2 1).diagonal 1 le_rfl (by norm_num)
  have h11 := absorptionProb_three 0 le_rfl
  simp only [fixedSizeSpectrum, show Icc 1 (3 - 1) = {1, 2} by rfl]
  rw [sum_pair (by norm_num)]
  simp only [Nat.reduceSub] at h11 h12 ⊢
  rw [h11, h12]
  norm_num

-- The absorption probabilities from `(1, 1)` sum to one over the targets when `N = 3`.
example (p : ℝ) (hp : 0 ≤ p) :
    absorptionProb 3 p 0 0 1 1 + ∑ r ∈ range 4, absorptionProb 3 p r (3 - r) 1 1 = 1 :=
  absorptionProb_add_sum 3 (by norm_num) hp (by norm_num)

-- They are probabilities.
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) : absorptionProb 3 p 0 3 1 1 ∈ Set.Icc 0 1 :=
  absorptionProb_mem_Icc 3 hp0 hp1 0 3 (by norm_num)

-- Without cell death the fixed-size spectrum sum is the exact `1/j²` law `N / (j (j+1))`,
-- in agreement with the hand computation at `N = 3`, `j = 2` above.
example : fixedSizeSpectrum 5 0 2 = 5 / 6 := by
  rw [fixedSizeSpectrum_zero (by norm_num) (by norm_num)]
  norm_num

example : fixedSizeSpectrum 3 0 2 = 1 / 2 := by
  rw [fixedSizeSpectrum_zero (by norm_num) (by norm_num)]
  norm_num

-- It also holds at `j = 1`, where the source's skeleton correction `w p₀ / q₀` vanishes.
example : fixedSizeSpectrum 4 0 1 = 2 := by
  rw [fixedSizeSpectrum_zero le_rfl (by norm_num)]
  norm_num

-- The same identity summed over the finite set `A` of targets.
example (p : ℝ) (hp : 0 ≤ p) : ∑ x ∈ absorbingTargets 3, absorptionProb 3 p x.1 x.2 1 1 = 1 :=
  sum_absorbingTargets_absorptionProb 3 (by norm_num) hp (by norm_num)

end DomainsTest.Biology.CancerGenomics.TumorFixedSizeHarmonic
