/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LogDeriv
public import MathlibExt.NumberTheory.LSeries.RiemannXi
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.PartialFractions
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZeroFreeRegion

/-!
# Comparing values of `Re (ξ'/ξ)` through the zeros of `ξ`

Internal helpers for `MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds`.
Write `K(s, u) = Re (1 / (s - u)) + Re (1 / (s - 1 + conj u))`, where `ξ` is the Riemann xi
function.

* `re_one_div_add_re_one_div_pos`: if `Re s > 1` and `ξ u = 0`, then `0 < K(s, u)`.
* `re_logDeriv_riemannXi_sub_nonneg`: if `Re s > 1`, `Re s₁ > 1` and `κ K(s₁, u) ≤ K(s, u)` for
  every zero `u` of `ξ`, then `0 ≤ Re (ξ'/ξ (s)) - κ Re (ξ'/ξ (s₁))`.
* `kernel_sub_le_re_logDeriv_riemannXi_sub`: under the same hypotheses, every zero `ρ` of `ξ`
  with `Re ρ ≠ 1 / 2` satisfies `K(s, ρ) - κ K(s₁, ρ) ≤ Re (ξ'/ξ (s)) - κ Re (ξ'/ξ (s₁))`.
-/

public section

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal

open Complex RiemannXi Set

/-- The zeros of `ζ` with positive real part. -/
private abbrev Zeros := {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re}

/-- The order of `ζ` at a zero, as a real number. -/
private noncomputable def mass (z : Zeros) : ℝ := analyticOrderNatAt riemannZeta z.val

/-- `K(s, u) = Re (1 / (s - u)) + Re (1 / (s - 1 + conj u))`. -/
private noncomputable def pairKernel (s u : ℂ) : ℝ :=
  (1 / (s - u)).re + (1 / (s - 1 + starRingEnd ℂ u)).re

/-- A zero of `ξ` is a zero of `ζ` with positive real part. -/
private theorem zeros_of_riemannXi_eq_zero {w : ℂ} (hw : riemannXi w = 0) :
    riemannZeta w = 0 ∧ 0 < w.re := by
  obtain ⟨hl, hr⟩ := riemannXi_mem_strip hw
  have h0 : w ≠ 0 := by rintro rfl; simp at hl
  have h1 : w ≠ 1 := by rintro rfl; simp at hr
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1] at hw
  have hc : completedRiemannZeta w = 0 := (mul_eq_zero.mp hw).resolve_left
    (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero)
  exact ⟨by rw [riemannZeta_def_of_ne_zero h0, hc, zero_div], hl⟩

private theorem riemannXi_eq_zero (z : Zeros) : riemannXi z.val = 0 :=
  (MetaMathlibExt.riemannXi_eq_zero_and_order_eq z.property.1 z.property.2).1

/-- `ξ (conj z) = conj (ξ z)`. -/
private theorem riemannXi_conj (z : ℂ) :
    riemannXi (starRingEnd ℂ z) = starRingEnd ℂ (riemannXi z) := by
  have h0 : ∀ w : ℂ, completedRiemannZeta₀ w = completedRiemannZeta w + 1 / w + 1 / (1 - w) :=
    fun w => by rw [completedRiemannZeta_eq]; ring
  have hc : completedRiemannZeta₀ (starRingEnd ℂ z) = starRingEnd ℂ (completedRiemannZeta₀ z) := by
    rw [h0, h0, completedRiemannZeta_conj]
    simp only [map_add, map_div₀, map_one, map_sub]
  unfold riemannXi
  rw [hc]
  simp only [map_add, map_mul, map_div₀, map_sub, map_one, map_ofNat]

/-- `ξ'/ξ (conj z) = conj (ξ'/ξ (z))`. -/
private theorem logDeriv_riemannXi_conj (z : ℂ) :
    logDeriv riemannXi (starRingEnd ℂ z) = starRingEnd ℂ (logDeriv riemannXi z) := by
  have hfun : (starRingEnd ℂ ∘ riemannXi ∘ starRingEnd ℂ) = riemannXi := by
    funext w
    simp [riemannXi_conj]
  have h := HasDerivAt.conj_conj (differentiable_riemannXi z).hasDerivAt
  rw [hfun] at h
  simp only [logDeriv_apply, h.deriv, riemannXi_conj, map_div₀]

private theorem analyticOrderAt_riemannXi_ne_top (u : ℂ) : analyticOrderAt riemannXi u ≠ ⊤ := by
  have h2 : analyticOrderAt riemannXi 2 ≠ ⊤ := by
    rw [(differentiable_riemannXi.analyticAt 2).analyticOrderAt_eq_zero.mpr
      (riemannXi_ne_zero_of_one_le_re (by norm_num))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := univ)
    (fun z _ => differentiable_riemannXi.analyticAt z) isPreconnected_univ (mem_univ 2)
    (mem_univ u) h2

/-- Every zero of `ζ` with positive real part has order at least one. -/
private theorem one_le_mass (z : Zeros) : 1 ≤ mass z := by
  have h := MetaMathlibExt.riemannXi_eq_zero_and_order_eq z.property.1 z.property.2
  have hne : analyticOrderAt riemannXi z.val ≠ 0 :=
    (differentiable_riemannXi.analyticAt z.val).analyticOrderAt_ne_zero.mpr h.1
  have hle : 1 ≤ analyticOrderNatAt riemannXi z.val := by
    unfold analyticOrderNatAt
    rcases ENat.ne_top_iff_exists.mp (analyticOrderAt_riemannXi_ne_top z.val) with ⟨n, hn⟩
    rw [← hn] at hne ⊢
    rw [ENat.toNat_natCast]
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hne)
  unfold mass
  rw [← h.2]
  exact_mod_cast hle

/-- `1 - z` is a zero of `ζ` with positive real part when `z` is one. -/
private def reflect (z : Zeros) : Zeros :=
  ⟨1 - z.val, zeros_of_riemannXi_eq_zero (by rw [riemannXi_one_sub]; exact riemannXi_eq_zero z)⟩

/-- `z ↦ 1 - z` as a permutation of the zeros of `ζ` with positive real part. -/
private def reflectEquiv : Zeros ≃ Zeros where
  toFun := reflect
  invFun := reflect
  left_inv z := Subtype.ext (sub_sub_cancel 1 z.val)
  right_inv z := Subtype.ext (sub_sub_cancel 1 z.val)

private theorem mass_reflect (z : Zeros) : mass (reflect z) = mass z := by
  have h1 := (MetaMathlibExt.riemannXi_eq_zero_and_order_eq z.property.1 z.property.2).2
  have h2 := (MetaMathlibExt.riemannXi_eq_zero_and_order_eq (reflect z).property.1
    (reflect z).property.2).2
  unfold mass
  rw [← h1, ← h2]
  exact congrArg (fun n : ℕ => (n : ℝ)) (MetaMathlibExt.analyticOrderNatAt_riemannXi_one_sub z.val)

private theorem re_one_div_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 / w).re := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  rw [one_div, Complex.inv_re]
  exact div_pos hw (Complex.normSq_pos.mpr hw0)

private theorem pairKernel_pos {s u : ℂ} (hs : 1 < s.re) (hu : riemannXi u = 0) :
    0 < pairKernel s u := by
  obtain ⟨h0, h1⟩ := riemannXi_mem_strip hu
  refine add_pos (re_one_div_pos ?_) (re_one_div_pos ?_)
  · simp only [Complex.sub_re]; linarith
  · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith

private theorem pairKernel_one_sub_conj (s u : ℂ) :
    pairKernel s (1 - starRingEnd ℂ u) = pairKernel s u := by
  unfold pairKernel
  simp only [map_sub, map_one, Complex.conj_conj]
  rw [add_comm]
  congr 2 <;> ring_nf

/-- For `Re s > 1`, the sum of `m(z) Re (1 / (s - z))` over the zeros `z` of `ζ` with positive
real part, with `m(z)` the order of the zero, is `Re (ξ'/ξ (s))`. -/
private theorem hasSum_re_one_div {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : Zeros => mass z * (1 / (s - z.val)).re) (logDeriv riemannXi s).re := by
  have h := MetaMathlibExt.riemannZeta_partial_fractions hs
  rw [MetaMathlibExt.logDeriv_riemannXi_eq hs, Complex.add_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re]
  exact h

private theorem hasSum_re_one_div_conj {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : Zeros => mass z * (1 / (s - starRingEnd ℂ z.val)).re)
      (logDeriv riemannXi s).re := by
  have h := hasSum_re_one_div (s := starRingEnd ℂ s) (by rwa [Complex.conj_re])
  rw [logDeriv_riemannXi_conj, Complex.conj_re] at h
  refine h.congr_fun fun z => ?_
  have e : starRingEnd ℂ s - z.val = starRingEnd ℂ (s - starRingEnd ℂ z.val) := by simp
  rw [e, one_div, one_div, ← map_inv₀, Complex.conj_re]

private theorem hasSum_re_one_div_reflect {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : Zeros => mass z * (1 / (s - 1 + starRingEnd ℂ z.val)).re)
      (logDeriv riemannXi s).re := by
  have h := reflectEquiv.hasSum_iff.mpr (hasSum_re_one_div_conj hs)
  refine h.congr_fun fun z => ?_
  have e : s - starRingEnd ℂ (1 - z.val) = s - 1 + starRingEnd ℂ z.val := by
    rw [map_sub, map_one]; ring
  change _ = mass (reflect z) * (1 / (s - starRingEnd ℂ (1 - z.val))).re
  rw [mass_reflect, e]

/-- For `Re s > 1`, the sum of `m(z) K(s, z)` over the zeros `z` of `ζ` with positive real part
is `2 Re (ξ'/ξ (s))`. -/
private theorem hasSum_pairKernel {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : Zeros => mass z * pairKernel s z.val) (2 * (logDeriv riemannXi s).re) := by
  have h := (hasSum_re_one_div hs).add (hasSum_re_one_div_reflect hs)
  rw [← two_mul] at h
  refine h.congr_fun fun z => ?_
  simp only [pairKernel]
  ring

private theorem pairKernel_sub_nonneg {s s₁ : ℂ} {κ : ℝ}
    (hK : ∀ u, riemannXi u = 0 → κ * pairKernel s₁ u ≤ pairKernel s u) (z : Zeros) :
    0 ≤ mass z * pairKernel s z.val - κ * (mass z * pairKernel s₁ z.val) := by
  have h := hK z.val (riemannXi_eq_zero z)
  have hm : 0 ≤ mass z := Nat.cast_nonneg _
  nlinarith [mul_nonneg hm (sub_nonneg.mpr h)]

-- If `Re s > 1` and `ξ u = 0`, then `0 < Re (1 / (s - u)) + Re (1 / (s - 1 + conj u))`.
theorem re_one_div_add_re_one_div_pos {s u : ℂ} (hs : 1 < s.re) (hu : riemannXi u = 0) :
    0 < (1 / (s - u)).re + (1 / (s - 1 + starRingEnd ℂ u)).re :=
  pairKernel_pos hs hu

-- Let `Re s > 1`, `Re s₁ > 1` and `κ` be real with `κ K(s₁, u) ≤ K(s, u)` for every zero `u` of
-- `ξ`, where `K(s, u) = Re (1 / (s - u)) + Re (1 / (s - 1 + conj u))`. Then
-- `0 ≤ Re (ξ'/ξ (s)) - κ Re (ξ'/ξ (s₁))`.
theorem re_logDeriv_riemannXi_sub_nonneg {s s₁ : ℂ} {κ : ℝ} (hs : 1 < s.re) (hs₁ : 1 < s₁.re)
    (hK : ∀ u, riemannXi u = 0 →
      κ * ((1 / (s₁ - u)).re + (1 / (s₁ - 1 + starRingEnd ℂ u)).re) ≤
        (1 / (s - u)).re + (1 / (s - 1 + starRingEnd ℂ u)).re) :
    0 ≤ (logDeriv riemannXi s).re - κ * (logDeriv riemannXi s₁).re := by
  have h := (hasSum_pairKernel hs).sub ((hasSum_pairKernel hs₁).mul_left κ)
  have h0 := h.nonneg (pairKernel_sub_nonneg hK)
  linarith

-- Under the hypotheses of `re_logDeriv_riemannXi_sub_nonneg`, every zero `ρ` of `ξ` with
-- `Re ρ ≠ 1 / 2` satisfies `K(s, ρ) - κ K(s₁, ρ) ≤ Re (ξ'/ξ (s)) - κ Re (ξ'/ξ (s₁))`.
theorem kernel_sub_le_re_logDeriv_riemannXi_sub {s s₁ ρ : ℂ} {κ : ℝ} (hs : 1 < s.re)
    (hs₁ : 1 < s₁.re)
    (hK : ∀ u, riemannXi u = 0 →
      κ * ((1 / (s₁ - u)).re + (1 / (s₁ - 1 + starRingEnd ℂ u)).re) ≤
        (1 / (s - u)).re + (1 / (s - 1 + starRingEnd ℂ u)).re)
    (hρ : riemannXi ρ = 0) (hρre : ρ.re ≠ 1 / 2) :
    (1 / (s - ρ)).re + (1 / (s - 1 + starRingEnd ℂ ρ)).re -
        κ * ((1 / (s₁ - ρ)).re + (1 / (s₁ - 1 + starRingEnd ℂ ρ)).re) ≤
      (logDeriv riemannXi s).re - κ * (logDeriv riemannXi s₁).re := by
  have hρ' : riemannXi (1 - starRingEnd ℂ ρ) = 0 := by
    rw [riemannXi_one_sub, riemannXi_conj, hρ, map_zero]
  let z₁ : Zeros := ⟨ρ, zeros_of_riemannXi_eq_zero hρ⟩
  let z₂ : Zeros := ⟨1 - starRingEnd ℂ ρ, zeros_of_riemannXi_eq_zero hρ'⟩
  have hne : z₁ ≠ z₂ := by
    intro h
    have h' := congrArg (fun z : Zeros => z.val.re) h
    simp only [z₁, z₂, Complex.sub_re, Complex.one_re, Complex.conj_re] at h'
    exact hρre (by linarith)
  have h := (hasSum_pairKernel hs).sub ((hasSum_pairKernel hs₁).mul_left κ)
  have hle := sum_le_hasSum ({z₁, z₂} : Finset Zeros) (fun z _ => pairKernel_sub_nonneg hK z) h
  rw [Finset.sum_pair hne] at hle
  have hD : 0 ≤ pairKernel s ρ - κ * pairKernel s₁ ρ := by
    have := hK ρ hρ
    change κ * pairKernel s₁ ρ ≤ pairKernel s ρ at this
    linarith
  have hm₁ : 1 ≤ mass z₁ := one_le_mass z₁
  have hm₂ : 1 ≤ mass z₂ := one_le_mass z₂
  change mass z₁ * pairKernel s ρ - κ * (mass z₁ * pairKernel s₁ ρ) +
      (mass z₂ * pairKernel s (1 - starRingEnd ℂ ρ) -
        κ * (mass z₂ * pairKernel s₁ (1 - starRingEnd ℂ ρ))) ≤ _ at hle
  rw [pairKernel_one_sub_conj, pairKernel_one_sub_conj] at hle
  change pairKernel s ρ - κ * pairKernel s₁ ρ ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hm₁ hD, mul_le_mul_of_nonneg_right hm₂ hD]

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds.Internal
