/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionFundamentalSequenceDivRpowTendsto

/-! # Tests for the growth of fundamental sequences of periodic Zeckendorf collections -/

open MetaMathlibExt Filter Asymptotics

/-- A sequence with `G n - α φ ^ n = O(φ ^ (n r))`, `φ > 1` and `r < 1` satisfies
`G n / φ ^ n → α`. -/
private theorem tendsto_div_pow_of_isBigO {G : ℕ → ℕ} {α φ r : ℝ} (hφ : 1 < φ) (hr : r < 1)
    (h : (fun n : ℕ => (G n : ℝ) - α * φ ^ n) =O[atTop] (fun n : ℕ => φ ^ ((n : ℝ) * r))) :
    Tendsto (fun n : ℕ => (G n : ℝ) / φ ^ n) atTop (nhds α) := by
  have hφ0 : 0 < φ := by linarith
  have hq0 : 0 < φ ^ (r - 1) := Real.rpow_pos_of_pos hφ0 _
  have hq1 : φ ^ (r - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hφ (by linarith)
  have h2 : (fun n : ℕ => ((G n : ℝ) - α * φ ^ n) * (φ ^ n)⁻¹) =O[atTop]
      (fun n : ℕ => (φ ^ (r - 1)) ^ n) := by
    refine (h.mul (isBigO_refl (fun n : ℕ => (φ ^ n)⁻¹) atTop)).congr_right fun n => ?_
    rw [mul_comm (n : ℝ) r, Real.rpow_mul_natCast hφ0.le, Real.rpow_sub hφ0, Real.rpow_one,
      div_pow, div_eq_mul_inv]
  have h3 := h2.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have h4 := h3.add_const α
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  have : φ ^ n ≠ 0 := pow_ne_zero n hφ0.ne'
  field_simp
  ring

/-- The exponent `γ = log_φ̃ φ` of the theorem lies strictly between `0` and `1`. -/
example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H H' : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ φ φ' : ℝ, 1 < φ ∧ φ < φ' ∧ 0 < Real.logb φ' φ ∧ Real.logb φ' φ < 1 := by
  obtain ⟨-, -, φ, φ', -, -, -, h1, h2, -⟩ := fundamentalSequence_div_rpow_tendsto L L' hL he hL'
    he' hsub hmono hpos hbij hmono' hpos' hbij'
  refine ⟨φ, φ', h1, h2, Real.logb_pos (h1.trans h2) h1, ?_⟩
  rw [← Real.logb_self_eq_one (h1.trans h2)]
  exact Real.logb_lt_logb (h1.trans h2) (by linarith) h2

/-- The first error bound gives `H n / φ ^ n → α` with `α > 0` and `φ > 1`. -/
example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H H' : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ α φ : ℝ, 0 < α ∧ 1 < φ ∧ Tendsto (fun n : ℕ => (H n : ℝ) / φ ^ n) atTop (nhds α) := by
  obtain ⟨α, -, φ, -, r, hα, -, h1, -, -, hr, hO, -, -⟩ :=
    fundamentalSequence_div_rpow_tendsto L L' hL he hL' he' hsub hmono hpos hbij hmono' hpos'
      hbij'
  exact ⟨α, φ, hα, h1, tendsto_div_pow_of_isBigO h1 hr hO⟩

/-- The second error bound gives `H̃ n / φ̃ ^ n → α̃` with `α̃ > 0` and `φ̃ > 1`. -/
example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H H' : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ α' φ' : ℝ, 0 < α' ∧ 1 < φ' ∧
      Tendsto (fun n : ℕ => (H' n : ℝ) / φ' ^ n) atTop (nhds α') := by
  obtain ⟨-, α', φ, φ', r, -, hα', h1, h2, -, hr, -, hO', -⟩ :=
    fundamentalSequence_div_rpow_tendsto L L' hL he hL' he' hsub hmono hpos hbij hmono' hpos'
      hbij'
  exact ⟨α', φ', hα', h1.trans h2, tendsto_div_pow_of_isBigO (h1.trans h2) hr hO'⟩

/-- The duality limit `H n / H̃ n ^ γ` exists, is positive, and `0 < γ < 1`. -/
example (L L' : List ℕ) (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length)
    (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H H' : ℕ → ℕ}
    (hmono : StrictMono H) (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      Tendsto (fun n : ℕ => (H n : ℝ) / (H' n : ℝ) ^ γ) atTop (nhds c) := by
  obtain ⟨α, α', φ, φ', -, hα, hα', h1, h2, -, -, -, -, hlim⟩ :=
    fundamentalSequence_div_rpow_tendsto L L' hL he hL' he' hsub hmono hpos hbij hmono' hpos'
      hbij'
  refine ⟨α / α' ^ Real.logb φ' φ, Real.logb φ' φ,
    div_pos hα (Real.rpow_pos_of_pos hα' _), Real.logb_pos (h1.trans h2) h1, ?_, hlim⟩
  rw [← Real.logb_self_eq_one (h1.trans h2)]
  exact Real.logb_lt_logb (h1.trans h2) (by linarith) h2
