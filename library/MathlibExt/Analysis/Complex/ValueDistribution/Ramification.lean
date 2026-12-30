/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Meromorphic.LogDeriv

import Mathlib.Tactic.Linarith

/-!
# The ramification divisor of a meromorphic function

For a meromorphic function `F` on `ℂ`, not locally constant anywhere, the ramification divisor is
the divisor of `F'` plus twice the divisor of poles of `F`. It is non-negative, it bounds the
positive parts of the divisors of `F'` and of `F' / (F - b) ^ 2`, and its logarithmic counting
function is given by Jensen's formula.
-/

@[expose] public section

open Metric Real Set Filter Topology MeromorphicOn

namespace ValueDistribution

variable {F : ℂ → ℂ}

-- The orders of `F` and `F'` at a point.
theorem exists_meromorphicOrderAt_deriv (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) (z : ℂ) :
    ∃ n m : ℤ, meromorphicOrderAt F z = n ∧ meromorphicOrderAt (deriv F) z = m ∧
      ((n < 0 ∧ m = n - 1) ∨ (0 ≤ n ∧ 0 ≤ m)) := by
  have hF0 : meromorphicOrderAt F z ≠ ⊤ := by simpa using hord 0 z
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hF0
  rcases lt_trichotomy n 0 with h | h | h
  · exact ⟨n, n - 1, hn.symm, meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast h.ne) hn.symm,
      .inl ⟨h, rfl⟩⟩
  · -- subtract the limit value
    have h0 : 0 ≤ meromorphicOrderAt F z := by rw [← hn, h]; rfl
    obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hF z)).2 h0
    have hFc : MeromorphicAt (fun z ↦ F z - c) z := (hF z).sub (MeromorphicAt.const c z)
    have h1 : Tendsto (fun z ↦ F z - c) (𝓝[≠] z) (𝓝 0) := by simpa using hc.sub_const c
    have h2 := (tendsto_zero_iff_meromorphicOrderAt_pos hFc).1 h1
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hord c z)
    rw [← hm] at h2
    have hm0 : 0 < m := by exact_mod_cast h2
    have h3 := meromorphicOrderAt_deriv_eq_sub_one (f := fun z ↦ F z - c)
      (by exact_mod_cast hm0.ne') hm.symm
    have h4 : deriv (fun z ↦ F z - c) = deriv F := by
      ext w
      exact deriv_sub_const c
    rw [h4] at h3
    exact ⟨n, m - 1, hn.symm, h3, .inr ⟨h.ge, by omega⟩⟩
  · exact ⟨n, n - 1, hn.symm,
      meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast h.ne') hn.symm, .inr ⟨h.le, by omega⟩⟩

theorem meromorphicOrderAt_deriv_ne_top (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) (z : ℂ) :
    meromorphicOrderAt (deriv F) z ≠ ⊤ := by
  obtain ⟨n, m, -, h, -⟩ := exists_meromorphicOrderAt_deriv hF hord z
  rw [h]
  exact WithTop.coe_ne_top

/-- The ramification divisor: the divisor of `F'` plus twice the divisor of poles of `F`. -/
noncomputable def ramDivisor (F : ℂ → ℂ) : Function.locallyFinsupp ℂ ℤ :=
  divisor (deriv F) univ + 2 • (divisor F univ)⁻

theorem ramDivisor_apply (F : ℂ → ℂ) (z : ℂ) :
    ramDivisor F z = divisor (deriv F) univ z + 2 * (divisor F univ z)⁻ := by
  simp [ramDivisor]

theorem ramDivisor_nonneg (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) : 0 ≤ ramDivisor F := by
  intro z
  change 0 ≤ ramDivisor F z
  obtain ⟨n, m, hn, hm, h⟩ := exists_meromorphicOrderAt_deriv hF hord z
  rw [ramDivisor_apply, divisor_apply (fun z _ ↦ hF.deriv z) (mem_univ z),
    divisor_apply (fun z _ ↦ hF z) (mem_univ z), hn, hm, WithTop.untop₀_coe, WithTop.untop₀_coe]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [negPart_eq_neg.2 h1.le]
    omega
  · rw [negPart_eq_zero.2 h1]
    omega

-- The positive part of the divisor of `F'` is bounded by the ramification divisor.
theorem max_divisor_deriv_le (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) (z : ℂ) :
    max 0 (divisor (deriv F) univ z) ≤ ramDivisor F z := by
  refine max_le (ramDivisor_nonneg hF hord z) ?_
  rw [ramDivisor_apply]
  have := negPart_nonneg (divisor F univ z)
  omega

-- The poles of `F - b` are those of `F`.
theorem negPart_divisor_sub_const (hF : Meromorphic F) (b z : ℂ) :
    (divisor (fun z ↦ F z - b) univ z)⁻ = (divisor F univ z)⁻ := by
  have h1 := negPart_divisor_add_of_analyticNhdOn_right (f₂ := fun _ ↦ -b) (U := univ)
    (fun z _ ↦ hF z) (fun z _ ↦ analyticAt_const)
  have h2 : F + (fun _ ↦ -b) = fun z ↦ F z - b := by
    ext w
    simp [sub_eq_add_neg]
  rw [h2] at h1
  have h3 := DFunLike.congr_fun h1 z
  simpa using h3

-- The function `F' / (F - b) ^ 2` is meromorphic with finite orders, and the positive part of its
-- divisor is bounded by the ramification divisor.
theorem divisor_deriv_div_sq (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) (b : ℂ) :
    Meromorphic (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) ∧
      (∀ z, meromorphicOrderAt (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) z ≠ ⊤) ∧
      ∀ z, divisor (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) univ z =
          divisor (deriv F) univ z - 2 * divisor (fun z ↦ F z - b) univ z ∧
        max 0 (divisor (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) univ z) ≤
          ramDivisor F z := by
  have hFb : Meromorphic fun z ↦ F z - b := hF.sub (Meromorphic.const b)
  have hi : Meromorphic fun z ↦ (F z - b)⁻¹ := hFb.inv
  have hii : Meromorphic fun z ↦ (F z - b)⁻¹ * (F z - b)⁻¹ := hi.mul hi
  have hg : Meromorphic fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹) := hF.deriv.mul hii
  have ho (z : ℂ) : ∃ m p : ℤ, meromorphicOrderAt (deriv F) z = m ∧
      meromorphicOrderAt (fun z ↦ F z - b) z = p ∧
      meromorphicOrderAt (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) z =
        ((m - 2 * p : ℤ) : WithTop ℤ) := by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (meromorphicOrderAt_deriv_ne_top hF hord z)
    obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (hord b z)
    refine ⟨m, p, hm.symm, hp.symm, ?_⟩
    have h1 : meromorphicOrderAt (fun z ↦ (F z - b)⁻¹) z = ((-p : ℤ) : WithTop ℤ) := by
      have h2 := meromorphicOrderAt_inv (f := fun z ↦ F z - b) (x := z)
      rw [← hp] at h2
      exact h2
    have h3 := meromorphicOrderAt_mul (hF.deriv z) (hii z)
    have h4 := meromorphicOrderAt_mul (hi z) (hi z)
    have h5 : meromorphicOrderAt (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) z =
        meromorphicOrderAt (deriv F) z +
          (meromorphicOrderAt (fun z ↦ (F z - b)⁻¹) z +
            meromorphicOrderAt (fun z ↦ (F z - b)⁻¹) z) := by
      rw [← h4]
      exact h3
    rw [h5, h1, ← hm]
    norm_cast
    ring_nf
  have hdiv (z : ℂ) : divisor (fun z ↦ deriv F z * ((F z - b)⁻¹ * (F z - b)⁻¹)) univ z =
      divisor (deriv F) univ z - 2 * divisor (fun z ↦ F z - b) univ z := by
    obtain ⟨m, p, hm, hp, h⟩ := ho z
    rw [divisor_apply (fun z _ ↦ hg z) (mem_univ z), divisor_apply (fun z _ ↦ hF.deriv z)
      (mem_univ z), divisor_apply (fun z _ ↦ hFb z) (mem_univ z), h, hm, hp]
    simp only [WithTop.untop₀_coe]
  refine ⟨hg, fun z ↦ ?_, fun z ↦ ⟨hdiv z, ?_⟩⟩
  · obtain ⟨m, p, -, -, h⟩ := ho z
    rw [h]
    exact WithTop.coe_ne_top
  · refine max_le (ramDivisor_nonneg hF hord z) ?_
    rw [hdiv, ramDivisor_apply, ← negPart_divisor_sub_const hF b z]
    have h1 := posPart_sub_negPart (divisor (fun z ↦ F z - b) univ z)
    have h2 := posPart_nonneg (divisor (fun z ↦ F z - b) univ z)
    omega

-- **Jensen's formula** for `F'` in terms of the ramification divisor.
theorem proximity_deriv_eq (hF : Meromorphic F) {R : ℝ} (hR : R ≠ 0) :
    proximity (deriv F) 0 R + (ramDivisor F).logCounting R =
      proximity (deriv F) ⊤ R + 2 * logCounting F ⊤ R -
        Real.log ‖meromorphicTrailingCoeffAt (deriv F) 0‖ := by
  have h1 := congrFun (proximity_sub_proximity_inv_eq_circleAverage hF.deriv) R
  rw [Pi.sub_apply, proximity_inv] at h1
  have h2 := Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const
    hF.deriv hR
  have h3 : (ramDivisor F).logCounting R =
      (divisor (deriv F) univ).logCounting R + 2 * logCounting F ⊤ R := by
    rw [ramDivisor, map_add, map_nsmul, logCounting_top]
    simp
  rw [h3, h2]
  linarith

theorem logCounting_ramDivisor_mono (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) :
    MonotoneOn (ramDivisor F).logCounting (Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono (ramDivisor_nonneg hF hord)

theorem logCounting_ramDivisor_nonneg (hF : Meromorphic F)
    (hord : ∀ b z, meromorphicOrderAt (fun z ↦ F z - b) z ≠ ⊤) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ (ramDivisor F).logCounting R :=
  Function.locallyFinsuppWithin.logCounting_nonneg (ramDivisor_nonneg hF hord) hR

end ValueDistribution
