/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.Chudnovsky.BranchJets
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.TauPValues

/-!
# The value of `E₂` at the CM point

Differentiate `j(41 z) = Ĵ(j(z))` twice at `τ*`. With `41τ* = τ' + 40`, `τ* = γτ'`
(`γ = [[-1, 1], [-1, 0]]`, `cτ' + d = -τ'`), `j' = -2πi j E₆/E₄`, Ramanujan's formulas and the
quasi-modular law of `E₂`, the first derivative reproduces `Ĵ' = 41/τ'²` and the second gives
`E₂(τ') = s₂ E₆(τ')/E₄(τ') + 3/(π Im τ')` with `Im τ' = √163/2`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.Chudnovsky

open Complex Filter
open scoped Real Topology

noncomputable section

private lemma isOpen_upperSet : IsOpen upperSet := isOpen_lt continuous_const continuous_im

-- The second derivative of `j`: `j'' = 2π² j (E₂E₆/(3E₄) - E₄ - 4E₆²/(3E₄²))`.
private def jpp (e2 e4 e6 J : ℂ) : ℂ :=
  2 * π ^ 2 * J * (e2 * e6 / (3 * e4) - e4 - 4 * e6 ^ 2 / (3 * e4 ^ 2))

-- Ramanujan's formulas give `j''` where `E₄ ≠ 0`.
private lemma hasDerivAt_deriv_kleinJ {z : ℂ} (hz : 0 < z.im) (h4 : E4c z ≠ 0) :
    HasDerivAt (deriv kleinJ) (jpp (E2c z) (E4c z) (E6c z) (kleinJ z)) z := by
  have hU : upperSet ∈ 𝓝 z := isOpen_upperSet.mem_nhds hz
  have hc : ContinuousAt E4c z := (differentiableOn_E4c.differentiableAt hU).continuousAt
  have hev : ∀ᶠ w in 𝓝 z, 0 < w.im ∧ E4c w ≠ 0 := Filter.inter_mem hU (hc.eventually_ne h4)
  have heq : deriv kleinJ =ᶠ[𝓝 z] fun w => -2 * π * I * kleinJ w * E6c w / E4c w :=
    hev.mono fun w hw => (hasDerivAt_kleinJ hw.1 hw.2).deriv
  have hd := (((hasDerivAt_kleinJ hz h4).const_mul (-2 * π * I)).mul
    (hasDerivAt_E6c hz)).div (hasDerivAt_E4c hz) h4
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold jpp
  simp only [Pi.mul_apply]
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma forty_one_tauStar_im_pos : 0 < (41 * tauStar).im := by
  rw [forty_one_mul_tauStar]
  simpa using tauP_im_pos

-- The Eisenstein values at `τ* = γτ'` (`cτ' + d = -τ'`) and at `41τ* = τ' + 40`.
private lemma E4c_tauStar : E4c tauStar = tauP ^ 4 * E4c tauP := by
  rw [tauStar_eq, E4c_moebius (-1) 1 (-1) 0 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma E6c_tauStar : E6c tauStar = tauP ^ 6 * E6c tauP := by
  rw [tauStar_eq, E6c_moebius (-1) 1 (-1) 0 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma E2c_tauStar : E2c tauStar = tauP ^ 2 * E2c tauP + 6 * tauP / (π * I) := by
  rw [tauStar_eq, E2c_moebius (-1) 1 (-1) 0 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma forty_one_tauStar_eq :
    41 * tauStar = ((1 : ℤ) * tauP + (40 : ℤ)) / ((0 : ℤ) * tauP + (1 : ℤ)) := by
  rw [forty_one_mul_tauStar]
  push_cast
  ring

private lemma E4c_forty_one_tauStar : E4c (41 * tauStar) = E4c tauP := by
  rw [forty_one_tauStar_eq, E4c_moebius 1 40 0 1 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma E6c_forty_one_tauStar : E6c (41 * tauStar) = E6c tauP := by
  rw [forty_one_tauStar_eq, E6c_moebius 1 40 0 1 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma E2c_forty_one_tauStar : E2c (41 * tauStar) = E2c tauP := by
  rw [forty_one_tauStar_eq, E2c_moebius 1 40 0 1 (by norm_num) tauP_im_pos]
  push_cast
  ring

private lemma E4c_tauP_ne_zero : E4c tauP ≠ 0 := fun h => by
  have := E4c_tauP_re_pos
  rw [h] at this
  simp at this

private lemma E6c_tauP_ne_zero : E6c tauP ≠ 0 := fun h => by
  have := E6c_tauP_re_pos
  rw [h] at this
  simp at this

private lemma tauP_ne_zero : tauP ≠ 0 := fun h => by
  have := tauP_im_pos
  rw [h] at this
  simp at this

-- Differentiating `j(41 z) = Ĵ(j(z))` twice at `τ*`, with `41τ* = τ' + 40`.
private lemma second_deriv_identity :
    41 * (41 * jpp (E2c tauP) (E4c tauP) (E6c tauP) J0) =
      jhat2 * (-2 * π * I * J0 * E6c tauStar / E4c tauStar) ^ 2 +
        41 / tauP ^ 2 * jpp (E2c tauStar) (E4c tauStar) (E6c tauStar) J0 := by
  obtain ⟨Jh, hJa, hev, hd1, hd2⟩ := exists_kleinJ_branch
  have hJS : kleinJ tauStar = J0 := kleinJ_tauStar.1.trans kleinJ_tauP
  have hJT : kleinJ (41 * tauStar) = J0 := kleinJ_tauStar.2.trans kleinJ_tauP
  have h4S : E4c tauStar ≠ 0 := by
    rw [E4c_tauStar]
    exact mul_ne_zero (pow_ne_zero _ tauP_ne_zero) E4c_tauP_ne_zero
  have h4T : E4c (41 * tauStar) ≠ 0 := by
    rw [E4c_forty_one_tauStar]
    exact E4c_tauP_ne_zero
  -- the left side: `z ↦ j(41 z)`
  have hderivL : deriv (fun z => kleinJ (41 * z)) = fun z => 41 * deriv kleinJ (41 * z) :=
    funext fun z => by rw [deriv_comp_mul_left, smul_eq_mul]
  have hL : HasDerivAt (fun z => 41 * deriv kleinJ (41 * z))
      (41 * (jpp (E2c (41 * tauStar)) (E4c (41 * tauStar)) (E6c (41 * tauStar))
        (kleinJ (41 * tauStar)) * 41)) tauStar := by
    have h1 : HasDerivAt (fun z : ℂ => 41 * z) 41 tauStar := by
      simpa using (hasDerivAt_id tauStar).const_mul (41 : ℂ)
    exact ((hasDerivAt_deriv_kleinJ forty_one_tauStar_im_pos h4T).comp tauStar h1).const_mul 41
  -- the right side: `z ↦ Ĵ(j(z))`
  have hU : upperSet ∈ 𝓝 tauStar := isOpen_upperSet.mem_nhds tauStar_im_pos
  have hJc : ContinuousAt kleinJ tauStar :=
    (differentiableOn_kleinJ.differentiableAt hU).continuousAt
  have hJh : ∀ᶠ z in 𝓝 tauStar, DifferentiableAt ℂ Jh (kleinJ z) := by
    have : ∀ᶠ w in 𝓝 (kleinJ tauStar), DifferentiableAt ℂ Jh w := by
      rw [hJS]
      exact hJa.eventually_analyticAt.mono fun w hw => hw.differentiableAt
    exact hJc.eventually this
  have hderivR : deriv (fun z => Jh (kleinJ z)) =ᶠ[𝓝 tauStar]
      fun z => deriv Jh (kleinJ z) * deriv kleinJ z := by
    filter_upwards [hJh, hU] with z hz hzU
    exact (hz.hasDerivAt.comp z
      (differentiableOn_kleinJ.differentiableAt (isOpen_upperSet.mem_nhds hzU)).hasDerivAt).deriv
  have hJd := hasDerivAt_kleinJ tauStar_im_pos h4S
  have hJh' : HasDerivAt (deriv Jh) (deriv (deriv Jh) (kleinJ tauStar)) (kleinJ tauStar) := by
    rw [hJS]
    exact hJa.deriv.differentiableAt.hasDerivAt
  have hR := (hJh'.comp tauStar hJd).mul (hasDerivAt_deriv_kleinJ tauStar_im_pos h4S)
  have hLR : (fun z => 41 * deriv kleinJ (41 * z)) =ᶠ[𝓝 tauStar]
      fun z => (deriv Jh ∘ kleinJ) z * deriv kleinJ z := by
    have := (show (fun z => kleinJ (41 * z)) =ᶠ[𝓝 tauStar] fun z => Jh (kleinJ z) from hev).deriv
    rw [hderivL] at this
    exact this.trans hderivR
  have huniq := hL.unique (hR.congr_of_eventuallyEq hLR)
  rw [hJd.deriv, Function.comp_apply, hJS, hd1, hd2, hJT, E2c_forty_one_tauStar,
    E4c_forty_one_tauStar, E6c_forty_one_tauStar] at huniq
  linear_combination huniq

/-- **The quasi-period at the CM point.**
$E_2(\tau') = s_2\,E_6(\tau')/E_4(\tau') + 6/(\pi\sqrt{163})$,
$s_2 = 1 - 6 \cdot 13591409/545140134$. -/
theorem E2c_tauP_re :
    (E2c tauP).re =
      (1 - 6 * 13591409 / 545140134) * (E6c tauP).re / (E4c tauP).re + 6 / (π * √163) := by
  set t := tauP with ht
  set e2 := E2c tauP with he2
  set e4 := E4c tauP with he4
  set e6 := E6c tauP with he6
  set a := e6 / e4 with ha
  set s : ℂ := ((√163 : ℝ) : ℂ) with hs
  have h4 : e4 ≠ 0 := E4c_tauP_ne_zero
  have h6 : e6 ≠ 0 := E6c_tauP_ne_zero
  have ht0 : t ≠ 0 := tauP_ne_zero
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs0 : s ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hs2 : s ^ 2 = 163 := by
    rw [hs, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha0 : a ≠ 0 := div_ne_zero h6 h4
  have hJ0 : (J0 : ℂ) ≠ 0 := by unfold J0; norm_num
  -- the discriminant relation in the form `a² = c e₄`
  have hc : a ^ 2 = e4 * (1 + 1728 / 640320 ^ 3) := by
    have h := E6c_sq_tauP
    have hC : e6 ^ 2 = e4 ^ 3 * (1 + 1728 / 640320 ^ 3) := by
      have h' := congrArg (fun x : ℝ => (x : ℂ)) h
      push_cast at h'
      rw [he4, he6, E4c_tauP_ofReal, E6c_tauP_ofReal]
      exact h'
    rw [ha, div_pow, hC]
    field_simp
  -- the identity of second derivatives, in terms of `a = E₆/E₄`
  have H := second_deriv_identity
  rw [E2c_tauStar, E4c_tauStar, E6c_tauStar] at H
  set X := e2 * a / 3 - e4 - 4 * a ^ 2 / 3 with hX
  have S1 : jpp e2 e4 e6 J0 = 2 * π ^ 2 * J0 * X := by
    unfold jpp
    rw [hX, ha]
    field_simp
  have hIinv : 6 * t / (π * I) = -6 * I * t / π := by
    rw [div_eq_div_iff (mul_ne_zero hpi I_ne_zero) hpi]
    linear_combination (6 * t * π) * I_sq
  have S2 : jpp (t ^ 2 * e2 + 6 * t / (π * I)) (t ^ 4 * e4) (t ^ 6 * e6) J0 =
      t ^ 4 * (2 * π ^ 2 * J0 * X) - 4 * π * I * J0 * t ^ 3 * a := by
    rw [hIinv]
    unfold jpp
    rw [hX, ha]
    field_simp
    ring
  have S3 : (-2 * π * I * J0 * (t ^ 6 * e6) / (t ^ 4 * e4)) ^ 2 =
      -(4 * π ^ 2 * J0 ^ 2 * t ^ 4 * a ^ 2) := by
    have : (-2 * π * I * J0 * (t ^ 6 * e6) / (t ^ 4 * e4)) ^ 2 =
        (2 * π * J0 * t ^ 2 * a) ^ 2 * I ^ 2 := by
      rw [ha]
      field_simp
    rw [this, I_sq]
    ring
  rw [S1, S2, S3] at H
  set B : ℂ := 2 / 3 - (s2 : ℂ) / 6 + J0 / (2 * (J0 - 1728)) with hB
  have S4 : jhat2 * -(4 * π ^ 2 * J0 ^ 2 * t ^ 4 * a ^ 2) =
      -(41 * (82 - t) * B * 4 * π ^ 2 * J0 * a ^ 2) := by
    unfold jhat2
    rw [← ht, ← hB]
    field_simp
  have S5 : 41 / t ^ 2 * (t ^ 4 * (2 * π ^ 2 * J0 * X) - 4 * π * I * J0 * t ^ 3 * a) =
      41 * t ^ 2 * (2 * π ^ 2 * J0 * X) - 164 * π * I * J0 * t * a := by
    field_simp
    ring
  rw [S4, S5] at H
  have H2 : 82 * π * J0 * (π * (82 - t) * (X + 2 * B * a ^ 2) - -2 * I * t * a) = 0 := by
    linear_combination H + 41 * (2 * π ^ 2 * J0 * X) * tauP_sq
  have H2' : π * (82 - t) * (X + 2 * B * a ^ 2) = -2 * I * t * a := by
    have := (mul_eq_zero.1 H2).resolve_left (by simp [hpi, hJ0])
    linear_combination this
  have hBval : B = 2 / 3 - (1 - 6 * 13591409 / 545140134) / 6 +
      -(640320 : ℂ) ^ 3 / (2 * (-(640320 : ℂ) ^ 3 - 1728)) := by
    rw [hB, s2, J0]
    push_cast
    ring
  have H3 : a / 3 * (π * (82 - t) * (e2 - (1 - 6 * 13591409 / 545140134) * a)) =
      a / 3 * (-6 * I * t) := by
    rw [hBval, hX] at H2'
    linear_combination H2' - (π * (82 - t) / (1 + 1728 / 640320 ^ 3)) * hc
  have H3' := mul_left_cancel₀ (div_ne_zero ha0 (by norm_num)) H3
  set E := e2 - (1 - 6 * 13591409 / 545140134) * a with hE
  have H4 : (s - I) * (π * s * E - 6) = 0 := by
    rw [ht, tauP, ← hs] at H3'
    linear_combination 2 * H3' + π * E * hs2 - 6 * s * I_sq
  have hsI : s - I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hs] at this
  have H5 : π * s * E = 6 := by
    linear_combination (mul_eq_zero.1 H4).resolve_left hsI
  have hC : e2 = (1 - 6 * 13591409 / 545140134) * e6 / e4 + 6 / (π * s) := by
    have hE' : e2 = (1 - 6 * 13591409 / 545140134) * a + E := by rw [hE]; ring
    have hE6 : E = 6 / (π * s) :=
      (eq_div_iff (mul_ne_zero hpi hs0)).2 (by linear_combination H5)
    rw [hE', hE6, ha]
    ring
  have hR : ((e2.re : ℝ) : ℂ) =
      (((1 - 6 * 13591409 / 545140134) * e6.re / e4.re + 6 / (π * √163) : ℝ) : ℂ) := by
    push_cast
    rw [← E2c_tauP_ofReal, ← E4c_tauP_ofReal, ← E6c_tauP_ofReal, ← hs]
    exact hC
  exact_mod_cast hR

end

end MathlibExt.Analysis.Ramanujan.Chudnovsky
