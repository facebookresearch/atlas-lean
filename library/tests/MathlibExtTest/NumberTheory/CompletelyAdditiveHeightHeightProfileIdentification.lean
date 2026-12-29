/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightHeightProfileIdentification

/-!
# Tests for height profile identification
-/

open Filter MetaMathlibExt

section

variable {H : ℕ → ℕ} (hH : IsHeightFunction H)
    {A : ℝ} (hA : 0 < A) {G : ℂ → ℂ}
    {C₁ C₂ κ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)

include hH hA hC₁ hC₂

-- A pole at one forces square-root growth and a linear cumulative profile.
example (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) 1 A G)
    {β : ℝ} (hb : 0 < β) (hb' : β < 1)
    (hN : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ β))) :
    β = 1 / 2 ∧ C₂ = 2 * (A * (riemannZeta 2).re) ^ (1 / 2 : ℝ) ∧
      Asymptotics.IsEquivalent atTop
        (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, {p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ))
        (fun x : ℝ => A * x) := by
  obtain ⟨he, _, hc, hs⟩ := heightProfile_identification hH zero_lt_one hA hM hC₁ hC₂ hb hb' hN
  refine ⟨by norm_num at he; exact he, ?_, by simpa using hs⟩
  norm_num [Real.Gamma_two] at hc
  exact hc

-- Conversely, a level exponent of two thirds pins down the pole at two.
example {r : ℝ} (hr : 0 < r)
    (hM : MeinardusHypotheses (fun k => ({p : ℕ | p.Prime ∧ H p = k}.ncard : ℝ)) r A G)
    (hN : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (Nat.card {m : ℕ // 0 < m ∧ H m = n} : ℝ))
      (fun n : ℕ => C₁ * (n : ℝ) ^ κ * Real.exp (C₂ * (n : ℝ) ^ (2 / 3 : ℝ)))) :
    r = 2 := by
  have he := (heightProfile_identification hH hr hA hM hC₁ hC₂
    (β := 2 / 3) (by norm_num) (by norm_num) hN).2.1
  norm_num at he
  exact he

end
