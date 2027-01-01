/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freezing of superhorizon modes in de Sitter space

For `k > 0`, the conformal-time mode equation on `τ < 0` has two independent solutions
`exp (∓ i * k * τ) * (1 ∓ i / (k * τ))`, and every classical solution is a unique
complex linear combination of them.
The Bunch–Davies mode determines the squared amplitude and its superhorizon limits.

## Main results

* `MathlibExt.Physics.freezing_superhorizon_modes` gives the time transformation,
  solution classification, Bunch–Davies characterization, and freezing limits.

Sources: D. Baumann, *TASI Lectures on Inflation*,
https://arxiv.org/abs/0907.5424v2, §12.2, Eqs. (189), (192)–(200);
T. S. Bunch and P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization
by point-splitting*, Proc. R. Soc. A 360 (1978), 117–134,
https://doi.org/10.1098/rspa.1978.0060;
L. Susskind, *The Theoretical Minimum*, Cosmology (Winter 2013), lecture 10,
https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-10.
-/

public section

open Set Filter
open scoped Topology

namespace MathlibExt.Physics

private noncomputable def scale (H τ : ℝ) : ℝ := -1 / (H * τ)

private noncomputable def conformalTime (H t : ℝ) : ℝ := -Real.exp (-H * t) / H

private noncomputable def basis (k τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
    (1 + Complex.I / ((k : ℂ) * (τ : ℂ)))

private noncomputable def basisDeriv (k τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
    (Complex.I * (k : ℂ) - 1 / (τ : ℂ) - Complex.I / ((k : ℂ) * (τ : ℂ) ^ 2))

private lemma time_identity (H : ℝ) (hH : 0 < H) (t : ℝ) :
    conformalTime H t < 0 ∧ scale H (conformalTime H t) = Real.exp (H * t) := by
  constructor
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) hH
  · unfold scale conformalTime
    rw [neg_mul, Real.exp_neg]
    field_simp [hH.ne', Real.exp_ne_zero]

private lemma ratio_identity (H k τ : ℝ) (hH : 0 < H) (hk : 0 < k) (hτ : τ < 0) :
    0 < k / (scale H τ * H) ∧ k / (scale H τ * H) = -k * τ := by
  have hτ0 : τ ≠ 0 := ne_of_lt hτ
  have heq : k / (scale H τ * H) = -k * τ := by
    unfold scale
    field_simp
  rw [heq]
  exact ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos hk) hτ, rfl⟩

private lemma basis_contDiff (k : ℝ) (hk : k ≠ 0) :
    ContDiffOn ℝ 2 (basis k) (Iio 0) := by
  have hc : ContDiffOn ℝ 2 (fun τ : ℝ => (τ : ℂ)) (Iio 0) :=
    Complex.ofRealCLM.contDiff.contDiffOn
  unfold basis
  simp only [div_eq_mul_inv]
  have h0 : ∀ τ ∈ Iio (0 : ℝ), (k : ℂ) * (τ : ℂ) ≠ 0 := fun τ hτ =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) (Complex.ofReal_ne_zero.mpr (ne_of_lt hτ))
  fun_prop (disch := apply h0; assumption)

private lemma basis_hasDerivAt (k τ : ℝ) (hk : k ≠ 0) (hτ : τ ≠ 0) :
    HasDerivAt (basis k) (basisDeriv k τ) τ := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 τ := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := τ)
  have hd := (((ht.const_mul (Complex.I * (k : ℂ))).cexp).mul
    ((hasDerivAt_const τ (1 : ℂ)).add
      ((hasDerivAt_const τ Complex.I).div (ht.const_mul (k : ℂ))
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) (Complex.ofReal_ne_zero.mpr hτ)))))
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply] at hd
  convert hd using 1
  · ext s
    simp only [basis, Pi.mul_apply, Pi.add_apply, Pi.div_apply, mul_assoc]
  · unfold basisDeriv
    simp only [mul_one, zero_mul, zero_add, zero_sub]
    field_simp [Complex.ofReal_ne_zero.mpr hk, Complex.ofReal_ne_zero.mpr hτ]
    ring_nf
    simp [Complex.I_sq]

private lemma amplitude_identity (H k τ : ℝ) (hH : 0 < H) (hk : 0 < k) (hτ : τ < 0) :
    ‖(1 / (Real.sqrt (2 * k) : ℂ)) * basis (-k) τ / (scale H τ : ℂ)‖ ^ 2 =
      H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2) := by
  have hs : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hk)
  have hs2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have hf : ‖1 + Complex.I / ((-k : ℂ) * (τ : ℂ))‖ ^ 2 =
      1 + 1 / (k * τ) ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.div_re, Complex.div_im]
    field_simp [hk.ne', ne_of_lt hτ]
  unfold basis scale
  simp only [norm_div, norm_mul, norm_one, div_pow, mul_pow, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, one_pow, one_mul]
  simp only [Complex.ofReal_neg]
  rw [hf]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hs2]
  field_simp [hH.ne', hk.ne', ne_of_lt hτ]
  ring

private lemma ratio_limit (H k : ℝ) (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fun τ => k / (scale H τ * H)) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have heq : (fun τ => k / (scale H τ * H)) =ᶠ[𝓝[Iio 0] (0 : ℝ)]
      (fun τ => -k * τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (ratio_identity H k τ hH hk hτ).2
  have hc : Continuous (fun τ : ℝ => -k * τ) := by fun_prop
  apply Filter.Tendsto.congr' heq.symm
  simpa using hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[Iio 0] (0 : ℝ) ≤ 𝓝 (0 : ℝ))

private lemma basisDeriv_hasDerivAt (k τ : ℝ) (hk : k ≠ 0) (hτ : τ ≠ 0) :
    HasDerivAt (basisDeriv k) (-((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * basis k τ) τ := by
  have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 τ := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := τ)
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have htc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hd := ((ht.const_mul (Complex.I * (k : ℂ))).cexp).mul
    (((hasDerivAt_const τ (Complex.I * (k : ℂ))).sub
      ((hasDerivAt_const τ (1 : ℂ)).div ht htc)).sub
      ((hasDerivAt_const τ Complex.I).div ((ht.pow 2).const_mul (k : ℂ))
        (mul_ne_zero hkc (pow_ne_zero 2 htc))))
  convert hd using 1
  · ext s
    simp only [basisDeriv, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, mul_assoc]
  · dsimp only [basis, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    push_cast
    field_simp [hkc, htc]
    ring_nf
    simp
    ring

private lemma wronskian (k τ : ℝ) (hk : k ≠ 0) (hτ : τ ≠ 0) :
    basis (-k) τ * basisDeriv k τ - basisDeriv (-k) τ * basis k τ =
      2 * Complex.I * (k : ℂ) := by
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have htc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have he : Complex.exp (Complex.I * (-k : ℂ) * (τ : ℂ)) *
      Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    congr 1
    ring
  unfold basis basisDeriv
  push_cast
  calc
    _ = (Complex.exp (Complex.I * (-k : ℂ) * (τ : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ))) * (2 * Complex.I * (k : ℂ)) := by
      field_simp [hkc, htc]
      ring_nf
    _ = _ := by rw [he, one_mul]

private def Solution (k : ℝ) (u : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u (Iio 0) ∧
    ∀ τ ∈ Iio 0, deriv (deriv u) τ + ((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ = 0

private noncomputable def linearMode (k : ℝ) (A B : ℂ) (τ : ℝ) : ℂ :=
  A * basis (-k) τ + B * basis k τ

private noncomputable def coefficientA (k : ℝ) (u : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (u τ * basisDeriv k τ - deriv u τ * basis k τ) / (2 * Complex.I * (k : ℂ))

private noncomputable def coefficientB (k : ℝ) (u : ℝ → ℂ) (τ : ℝ) : ℂ :=
  (basis (-k) τ * deriv u τ - basisDeriv (-k) τ * u τ) / (2 * Complex.I * (k : ℂ))

private lemma solution_hasDerivAt (k : ℝ) (u : ℝ → ℂ) (hu : Solution k u)
    (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt u (deriv u τ) τ ∧
      HasDerivAt (deriv u) (-((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ) τ := by
  have hd := hu.1.differentiableOn (by norm_num)
  have hd' := (hu.1.deriv_of_isOpen isOpen_Iio (m := 1) (by norm_num)).differentiableOn
    (by norm_num)
  refine ⟨(hd.differentiableAt (isOpen_Iio.mem_nhds hτ)).hasDerivAt, ?_⟩
  convert (hd'.differentiableAt (isOpen_Iio.mem_nhds hτ)).hasDerivAt using 1
  linear_combination -hu.2 τ hτ

private lemma linearMode_hasDerivAt (k : ℝ) (hk : k ≠ 0) (A B : ℂ)
    (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt (linearMode k A B)
      (A * basisDeriv (-k) τ + B * basisDeriv k τ) τ := by
  exact ((basis_hasDerivAt (-k) τ (neg_ne_zero.mpr hk) (ne_of_lt hτ)).const_mul A).add
    ((basis_hasDerivAt k τ hk (ne_of_lt hτ)).const_mul B)

private lemma linearMode_solution (k : ℝ) (hk : k ≠ 0) (A B : ℂ) :
    Solution k (linearMode k A B) := by
  have hA : ContDiffOn ℝ 2 (fun τ => A * basis (-k) τ) (Iio 0) :=
    contDiffOn_const.mul (basis_contDiff (-k) (neg_ne_zero.mpr hk))
  have hB : ContDiffOn ℝ 2 (fun τ => B * basis k τ) (Iio 0) :=
    contDiffOn_const.mul (basis_contDiff k hk)
  refine ⟨hA.add hB, ?_⟩
  intro τ hτ
  have hd : deriv (linearMode k A B) =ᶠ[𝓝 τ]
      (fun s => A * basisDeriv (-k) s + B * basisDeriv k s) := by
    filter_upwards [isOpen_Iio.mem_nhds hτ] with s hs
    exact (linearMode_hasDerivAt k hk A B s hs).deriv
  rw [hd.deriv_eq]
  have hd2 : HasDerivAt (fun s => A * basisDeriv (-k) s + B * basisDeriv k s)
      (-((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * linearMode k A B τ) τ := by
    convert ((basisDeriv_hasDerivAt (-k) τ (neg_ne_zero.mpr hk) (ne_of_lt hτ)).const_mul A).add
      ((basisDeriv_hasDerivAt k τ hk (ne_of_lt hτ)).const_mul B) using 1
    simp only [neg_sq, linearMode]
    ring
  rw [hd2.deriv]
  ring

private lemma coefficient_derivatives (k : ℝ) (hk : k ≠ 0) (u : ℝ → ℂ)
    (hu : Solution k u) (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt (coefficientA k u) 0 τ ∧ HasDerivAt (coefficientB k u) 0 τ := by
  obtain ⟨hd, hd'⟩ := solution_hasDerivAt k u hu τ hτ
  have hf := basis_hasDerivAt (-k) τ (neg_ne_zero.mpr hk) (ne_of_lt hτ)
  have hg := basis_hasDerivAt k τ hk (ne_of_lt hτ)
  have hf' := basisDeriv_hasDerivAt (-k) τ (neg_ne_zero.mpr hk) (ne_of_lt hτ)
  have hg' := basisDeriv_hasDerivAt k τ hk (ne_of_lt hτ)
  constructor
  · convert ((hd.mul hg').sub (hd'.mul hg)).div_const (2 * Complex.I * (k : ℂ)) using 1
    · rfl
    · ring
  · convert ((hf.mul hd').sub (hf'.mul hd)).div_const (2 * Complex.I * (k : ℂ)) using 1
    · rfl
    · simp only [neg_sq]
      ring

private lemma coefficient_representation (k : ℝ) (hk : k ≠ 0) (u : ℝ → ℂ)
    (τ : ℝ) (hτ : τ < 0) :
    linearMode k (coefficientA k u τ) (coefficientB k u τ) τ = u τ := by
  have hw := wronskian k τ hk (ne_of_lt hτ)
  have hw0 : 2 * Complex.I * (k : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk)
  unfold linearMode coefficientA coefficientB
  field_simp [hw0, Complex.ofReal_ne_zero.mpr hk]
  linear_combination (u τ) * hw

private lemma coefficients_recover (k : ℝ) (hk : k ≠ 0) (A B : ℂ)
    (τ : ℝ) (hτ : τ < 0) :
    coefficientA k (linearMode k A B) τ = A ∧
      coefficientB k (linearMode k A B) τ = B := by
  have hw := wronskian k τ hk (ne_of_lt hτ)
  have hw0 : 2 * Complex.I * (k : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk)
  unfold coefficientA coefficientB
  rw [(linearMode_hasDerivAt k hk A B τ hτ).deriv]
  unfold linearMode
  constructor
  · field_simp [hw0, Complex.ofReal_ne_zero.mpr hk]
    linear_combination A * hw
  · field_simp [hw0, Complex.ofReal_ne_zero.mpr hk]
    linear_combination B * hw

private lemma classification (k : ℝ) (hk : k ≠ 0) (u : ℝ → ℂ) :
    Solution k u ↔ ∃! p : ℂ × ℂ, EqOn u (linearMode k p.1 p.2) (Iio 0) := by
  constructor
  · intro hu
    have hcA := fun τ hτ => (coefficient_derivatives k hk u hu τ hτ).1
    have hcB := fun τ hτ => (coefficient_derivatives k hk u hu τ hτ).2
    have hA : ∀ τ ∈ Iio (0 : ℝ), coefficientA k u τ = coefficientA k u (-1) := by
      intro τ hτ
      exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected
        (fun s hs => (hcA s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hcA s hs).deriv) hτ (by norm_num)
    have hB : ∀ τ ∈ Iio (0 : ℝ), coefficientB k u τ = coefficientB k u (-1) := by
      intro τ hτ
      exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio 0).isPreconnected
        (fun s hs => (hcB s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hcB s hs).deriv) hτ (by norm_num)
    refine ⟨(coefficientA k u (-1), coefficientB k u (-1)), ?_, ?_⟩
    · intro τ hτ
      rw [← hA τ hτ, ← hB τ hτ]
      exact (coefficient_representation k hk u τ hτ).symm
    · intro p hp
      have hd := hp.deriv isOpen_Iio
      have ha := (coefficients_recover k hk p.1 p.2 (-1) (by norm_num)).1
      have hb := (coefficients_recover k hk p.1 p.2 (-1) (by norm_num)).2
      apply Prod.ext
      · change p.1 = coefficientA k u (-1)
        rw [← ha]
        unfold coefficientA
        rw [hp (by norm_num), hd (by norm_num)]
      · change p.2 = coefficientB k u (-1)
        rw [← hb]
        unfold coefficientB
        rw [hp (by norm_num), hd (by norm_num)]
  · rintro ⟨p, hp, _⟩
    have hm := linearMode_solution k hk p.1 p.2
    refine ⟨hm.1.congr hp, ?_⟩
    intro τ hτ
    rw [(hp.deriv isOpen_Iio |>.deriv isOpen_Iio) hτ, hp hτ]
    exact hm.2 τ hτ

private lemma freezing_limits (H k : ℝ) (hk : 0 < k) (φ : ℝ → ℂ)
    (hφ : ∀ τ ∈ Iio (0 : ℝ), ‖φ τ‖ ^ 2 =
      H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) :
    Tendsto (fun τ => ‖φ τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (H ^ 2 / (2 * k ^ 3))) ∧
      Tendsto (fun τ => k ^ 3 * ‖φ τ‖ ^ 2 / (2 * Real.pi ^ 2))
        (𝓝[Iio 0] (0 : ℝ)) (𝓝 ((H / (2 * Real.pi)) ^ 2)) := by
  have heq : (fun τ => ‖φ τ‖ ^ 2) =ᶠ[𝓝[Iio 0] (0 : ℝ)]
      (fun τ => H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hφ τ hτ
  have hc : Continuous (fun τ : ℝ => H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) := by
    fun_prop
  have hl : Tendsto (fun τ => ‖φ τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ))
      (𝓝 (H ^ 2 / (2 * k ^ 3))) := by
    apply Filter.Tendsto.congr' heq.symm
    simpa using hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Iio 0] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  refine ⟨hl, ?_⟩
  have hp := (hl.const_mul (k ^ 3)).div_const (2 * Real.pi ^ 2)
  convert hp using 1
  field_simp [hk.ne', Real.pi_ne_zero]

private lemma star_basis (k τ : ℝ) : star (basis k τ) = basis (-k) τ := by
  simp [basis, ← Complex.exp_conj, neg_mul, mul_neg, div_neg, neg_div]

private lemma canonical_normalization (k : ℝ) (hk : 0 < k) (τ : ℝ) (hτ : τ < 0) :
    let u := linearMode k (1 / (Real.sqrt (2 * k) : ℂ)) 0
    u τ * deriv (fun s => star (u s)) τ - star (u τ) * deriv u τ = Complex.I := by
  dsimp only
  have hs2 : (Real.sqrt (2 * k) : ℂ) ^ 2 = 2 * (k : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have hstar : (fun s => star (linearMode k (1 / (Real.sqrt (2 * k) : ℂ)) 0 s)) =
      linearMode k 0 (1 / (Real.sqrt (2 * k) : ℂ)) := by
    funext s
    simp [linearMode, star_basis]
  rw [hstar, (linearMode_hasDerivAt k hk.ne' 0 _ τ hτ).deriv,
    (linearMode_hasDerivAt k hk.ne' _ 0 τ hτ).deriv]
  simp only [linearMode, zero_mul, add_zero, zero_add, star_mul, star_div₀, star_one,
    star_basis, neg_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hw := wronskian k τ hk.ne' (ne_of_lt hτ)
  calc
    _ = (basis (-k) τ * basisDeriv k τ - basisDeriv (-k) τ * basis k τ) /
        (Real.sqrt (2 * k) : ℂ) ^ 2 := by ring
    _ = _ := by rw [hw, hs2]; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']

private lemma correction_limit (k : ℝ) :
    Tendsto (fun τ : ℝ => Complex.I / ((k : ℂ) * (τ : ℂ))) atBot (𝓝 (0 : ℂ)) := by
  have ht : Tendsto (fun τ : ℝ => τ⁻¹) atBot (𝓝 (0 : ℝ)) := tendsto_inv_atBot_zero
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  convert hc.const_mul (Complex.I / (k : ℂ)) using 1
  · funext τ
    simp only [Function.comp_apply, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

private lemma mode_ratio (k : ℝ) (hk : 0 < k) (A B : ℂ) (τ : ℝ) :
    linearMode k A B τ /
        (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ)) =
      (Real.sqrt (2 * k) : ℂ) *
        (A * (1 - Complex.I / ((k : ℂ) * (τ : ℂ))) +
          B * Complex.exp (2 * Complex.I * (k : ℂ) * (τ : ℂ)) *
            (1 + Complex.I / ((k : ℂ) * (τ : ℂ)))) := by
  have hs : (Real.sqrt (2 * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold linearMode basis
  simp only [Complex.ofReal_neg, mul_neg]
  rw [he]
  field_simp [hs, Complex.exp_ne_zero]
  ring

private lemma bd_asymptotic (k : ℝ) (hk : 0 < k) :
    Tendsto (fun τ => linearMode k (1 / (Real.sqrt (2 * k) : ℂ)) 0 τ /
      (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ)))
        atBot (𝓝 (1 : ℂ)) := by
  have hs : (Real.sqrt (2 * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : (fun τ => linearMode k (1 / (Real.sqrt (2 * k) : ℂ)) 0 τ /
      (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ))) =
        (fun τ : ℝ => 1 - Complex.I / ((k : ℂ) * (τ : ℂ))) := by
    funext τ
    rw [mode_ratio k hk]
    simp only [zero_mul, add_zero, one_div]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [he]
  simpa using (tendsto_const_nhds.sub (correction_limit k))

private lemma asymptotic_coefficients (k : ℝ) (hk : 0 < k) (A B : ℂ)
    (hl : Tendsto (fun τ => linearMode k A B τ /
      (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ)))
        atBot (𝓝 (1 : ℂ))) :
    A = 1 / (Real.sqrt (2 * k) : ℂ) ∧ B = 0 := by
  let q : ℕ → ℝ := fun n => (-Real.pi / k) * (n : ℝ)
  let δ : ℝ := Real.pi / (2 * k)
  have hq : Tendsto q atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (div_neg_of_neg_of_pos
      (neg_neg_of_pos Real.pi_pos) hk)
  have hs : Tendsto (fun n => q n - δ) atTop atBot := by
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_right atTop (-δ) hq
  have hphase : ∀ n, Complex.exp (2 * Complex.I * (k : ℂ) * (q n : ℂ)) = 1 := by
    intro n
    have he : 2 * Complex.I * (k : ℂ) * (q n : ℂ) =
        (n : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [q]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
    rw [he, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    simp
  have hshift : ∀ n, Complex.exp (2 * Complex.I * (k : ℂ) * ((q n - δ : ℝ) : ℂ)) = -1 := by
    intro n
    have he : 2 * Complex.I * (k : ℂ) * ((q n - δ : ℝ) : ℂ) =
        2 * Complex.I * (k : ℂ) * (q n : ℂ) - (Real.pi : ℂ) * Complex.I := by
      dsimp only [δ]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
    rw [he, sub_eq_add_neg, Complex.exp_add, hphase, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have hc1 := (correction_limit k).comp hq
  have hc2 := (correction_limit k).comp hs
  have hplus : (Real.sqrt (2 * k) : ℂ) * (A + B) = 1 := by
    apply tendsto_nhds_unique ?_ (hl.comp hq)
    have he : (fun n => linearMode k A B (q n) /
      (Complex.exp (-Complex.I * (k : ℂ) * (q n : ℂ)) / (Real.sqrt (2 * k) : ℂ))) =
        (fun n => (Real.sqrt (2 * k) : ℂ) *
          (A * (1 - Complex.I / ((k : ℂ) * (q n : ℂ))) +
            B * (1 + Complex.I / ((k : ℂ) * (q n : ℂ))))) := by
      funext n
      rw [mode_ratio k hk, hphase]
      simp
    dsimp only [Function.comp_def]
    rw [he]
    simpa using! (((tendsto_const_nhds (x := (1 : ℂ))).sub hc1).const_mul A |>.add
      (((tendsto_const_nhds (x := (1 : ℂ))).add hc1).const_mul B)).const_mul (Real.sqrt (2 * k) : ℂ)
  have hminus : (Real.sqrt (2 * k) : ℂ) * (A - B) = 1 := by
    apply tendsto_nhds_unique ?_ (hl.comp hs)
    have he : (fun n => linearMode k A B (q n - δ) /
      (Complex.exp (-Complex.I * (k : ℂ) * ((q n - δ : ℝ) : ℂ)) /
        (Real.sqrt (2 * k) : ℂ))) =
        (fun n => (Real.sqrt (2 * k) : ℂ) *
          (A * (1 - Complex.I / ((k : ℂ) * ((q n - δ : ℝ) : ℂ))) -
            B * (1 + Complex.I / ((k : ℂ) * ((q n - δ : ℝ) : ℂ))))) := by
      funext n
      rw [mode_ratio k hk, hshift]
      ring
    dsimp only [Function.comp_def]
    rw [he]
    simpa using! (((tendsto_const_nhds (x := (1 : ℂ))).sub hc2).const_mul A |>.sub
      (((tendsto_const_nhds (x := (1 : ℂ))).add hc2).const_mul B)).const_mul (Real.sqrt (2 * k) : ℂ)
  have hr : (Real.sqrt (2 * k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · apply (eq_div_iff hr).mpr
    linear_combination hplus / 2 + hminus / 2
  · apply (mul_eq_zero.mp (by linear_combination hplus / 2 - hminus / 2 :
      (Real.sqrt (2 * k) : ℂ) * B = 0)).resolve_left hr

private lemma classical_derivatives (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ 2 φ (Iio 0))
    (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt φ (deriv φ τ) τ ∧ HasDerivAt (deriv φ) (deriv (deriv φ) τ) τ := by
  refine ⟨(hφ.differentiableOn (by norm_num) |>.differentiableAt
    (isOpen_Iio.mem_nhds hτ)).hasDerivAt, ?_⟩
  exact (hφ.deriv_of_isOpen isOpen_Iio (m := 1) (by norm_num) |>.differentiableOn
    (by norm_num) |>.differentiableAt (isOpen_Iio.mem_nhds hτ)).hasDerivAt

private lemma time_hasDerivAt (H : ℝ) (hH : 0 < H) (t : ℝ) :
    HasDerivAt (conformalTime H) (Real.exp (-H * t)) t := by
  convert (((hasDerivAt_id t).const_mul (-H)).exp.neg).div_const H using 1
  · funext s
    simp only [conformalTime, Pi.neg_apply, neg_mul, id_eq]
  · simp only [id_eq, mul_one]
    field_simp [hH.ne']

private lemma time_surjective (H : ℝ) (hH : 0 < H) (τ : ℝ) (hτ : τ < 0) :
    ∃ t, conformalTime H t = τ := by
  refine ⟨-Real.log (-H * τ) / H, ?_⟩
  have hp : 0 < -H * τ := mul_pos_of_neg_of_neg (neg_neg_of_pos hH) hτ
  have ht : -H * (-Real.log (-H * τ) / H) = Real.log (-H * τ) := by
    field_simp [hH.ne']
  unfold conformalTime
  rw [ht, Real.exp_log hp]
  field_simp

private lemma scale_hasDerivAt (H : ℝ) (hH : 0 < H) (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt (fun s => (scale H s : ℂ)) ((1 / (H * τ ^ 2) : ℝ) : ℂ) τ := by
  have hd : HasDerivAt (scale H) (1 / (H * τ ^ 2)) τ := by
    convert (hasDerivAt_const τ (-1 : ℝ)).div ((hasDerivAt_id τ).const_mul H)
      (mul_ne_zero hH.ne' (ne_of_lt hτ)) using 1
    · rfl
    · simp only [id_eq, mul_one, zero_mul, zero_sub, neg_mul, one_mul, neg_neg]
      field_simp [hH.ne', ne_of_lt hτ]
  exact hd.ofReal_comp

private lemma scaleDeriv_hasDerivAt (H : ℝ) (hH : 0 < H) (τ : ℝ) (hτ : τ < 0) :
    HasDerivAt (fun s => ((1 / (H * s ^ 2) : ℝ) : ℂ))
      ((-2 / (H * τ ^ 3) : ℝ) : ℂ) τ := by
  have hd : HasDerivAt (fun s => 1 / (H * s ^ 2)) (-2 / (H * τ ^ 3)) τ := by
    convert (hasDerivAt_const τ (1 : ℝ)).div (((hasDerivAt_id τ).pow 2).const_mul H)
      (mul_ne_zero hH.ne' (pow_ne_zero 2 (ne_of_lt hτ))) using 1
    · ext s
      simp only [Pi.div_apply, Pi.pow_apply, id_eq]
    · simp only [Pi.pow_apply, id_eq, mul_one, zero_mul, zero_sub]
      field_simp [hH.ne', ne_of_lt hτ]
      ring
  exact hd.ofReal_comp

private lemma rescaled_residual (H k : ℝ) (hH : 0 < H) (φ : ℝ → ℂ)
    (hφ : ContDiffOn ℝ 2 φ (Iio 0)) (τ : ℝ) (hτ : τ < 0) :
    deriv (deriv (fun s => (scale H s : ℂ) * φ s)) τ +
      ((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * ((scale H τ : ℂ) * φ τ) =
        (scale H τ : ℂ) * (deriv (deriv φ) τ - ((2 / τ : ℝ) : ℂ) * deriv φ τ +
          ((k ^ 2 : ℝ) : ℂ) * φ τ) := by
  have hd : deriv (fun s => (scale H s : ℂ) * φ s) =ᶠ[𝓝 τ]
      (fun s => ((1 / (H * s ^ 2) : ℝ) : ℂ) * φ s + (scale H s : ℂ) * deriv φ s) := by
    filter_upwards [isOpen_Iio.mem_nhds hτ] with s hs
    exact ((scale_hasDerivAt H hH s hs).mul (classical_derivatives φ hφ s hs).1).deriv
  rw [hd.deriv_eq]
  have hd2 := ((scaleDeriv_hasDerivAt H hH τ hτ).mul (classical_derivatives φ hφ τ hτ).1).add
    ((scale_hasDerivAt H hH τ hτ).mul (classical_derivatives φ hφ τ hτ).2)
  have hd2' : deriv (fun s => ((1 / (H * s ^ 2) : ℝ) : ℂ) * φ s +
      (scale H s : ℂ) * deriv φ s) τ =
      ((-2 / (H * τ ^ 3) : ℝ) : ℂ) * φ τ + ((1 / (H * τ ^ 2) : ℝ) : ℂ) * deriv φ τ +
        (((1 / (H * τ ^ 2) : ℝ) : ℂ) * deriv φ τ + (scale H τ : ℂ) * deriv (deriv φ) τ) := by
    simpa only [Pi.add_apply] using! hd2.deriv
  rw [hd2']
  unfold scale
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH.ne', Complex.ofReal_ne_zero.mpr (ne_of_lt hτ)]
  ring

private lemma cosmic_residual (H k : ℝ) (hH : 0 < H) (φ : ℝ → ℂ)
    (hφ : ContDiffOn ℝ 2 φ (Iio 0)) (t : ℝ) :
    let τ := conformalTime H t
    deriv (deriv (fun s => φ (conformalTime H s))) t +
      ((3 * H : ℝ) : ℂ) * deriv (fun s => φ (conformalTime H s)) t +
        ((k ^ 2 / Real.exp (H * t) ^ 2 : ℝ) : ℂ) * φ τ =
          ((H ^ 2 * τ ^ 2 : ℝ) : ℂ) *
            (deriv (deriv φ) τ - ((2 / τ : ℝ) : ℂ) * deriv φ τ + ((k ^ 2 : ℝ) : ℂ) * φ τ) := by
  dsimp only
  have hd1 : ∀ s, HasDerivAt (fun s => φ (conformalTime H s))
      ((Real.exp (-H * s) : ℂ) * deriv φ (conformalTime H s)) s := by
    intro s
    simpa only [Function.comp_def, Complex.real_smul] using!
      ((classical_derivatives φ hφ (conformalTime H s) (time_identity H hH s).1).1.scomp
        s (time_hasDerivAt H hH s))
  have hd : deriv (fun s => φ (conformalTime H s)) =
      (fun s => (Real.exp (-H * s) : ℂ) * deriv φ (conformalTime H s)) :=
    funext fun s => (hd1 s).deriv
  rw [hd]
  have he : HasDerivAt (fun s => (Real.exp (-H * s) : ℂ))
      ((-H * Real.exp (-H * t) : ℝ) : ℂ) t := by
    convert (((hasDerivAt_id t).const_mul (-H)).exp).ofReal_comp using 1
    · ext s
      simp only [id_eq]
    · simp only [id_eq, mul_one]
      congr 1
      ring
  have hp : HasDerivAt (fun s => deriv φ (conformalTime H s))
      ((Real.exp (-H * t) : ℂ) * deriv (deriv φ) (conformalTime H t)) t := by
    simpa only [Function.comp_def, Complex.real_smul] using!
      ((classical_derivatives φ hφ (conformalTime H t) (time_identity H hH t).1).2.scomp
        t (time_hasDerivAt H hH t))
  have hh : deriv (fun s => (Real.exp (-H * s) : ℂ) * deriv φ (conformalTime H s)) t =
      ((-H * Real.exp (-H * t) : ℝ) : ℂ) * deriv φ (conformalTime H t) +
        (Real.exp (-H * t) : ℂ) *
          ((Real.exp (-H * t) : ℂ) * deriv (deriv φ) (conformalTime H t)) := by
    simpa only [Pi.mul_apply] using! (he.mul hp).deriv
  rw [hh]
  unfold conformalTime
  simp only [neg_mul, Real.exp_neg]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH.ne', Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)]
  ring

private lemma cosmic_equivalence (H k : ℝ) (hH : 0 < H) (φ : ℝ → ℂ)
    (hφ : ContDiffOn ℝ 2 φ (Iio 0)) :
    (∀ t : ℝ, deriv (deriv (fun s => φ (conformalTime H s))) t +
      ((3 * H : ℝ) : ℂ) * deriv (fun s => φ (conformalTime H s)) t +
        ((k ^ 2 / Real.exp (H * t) ^ 2 : ℝ) : ℂ) * φ (conformalTime H t) = 0) ↔
      Solution k (fun τ => (scale H τ : ℂ) * φ τ) := by
  have ha : ContDiffOn ℝ 2 (fun τ => (scale H τ : ℂ)) (Iio 0) := by
    have hr : ContDiffOn ℝ 2 (scale H) (Iio 0) := by
      unfold scale
      fun_prop (disch := intro τ hτ; exact mul_ne_zero hH.ne' (ne_of_lt hτ))
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hr
  have ha0 : ∀ τ ∈ Iio (0 : ℝ), (scale H τ : ℂ) ≠ 0 := by
    intro τ hτ
    apply Complex.ofReal_ne_zero.mpr
    exact div_ne_zero (by norm_num) (mul_ne_zero hH.ne' (ne_of_lt hτ))
  have ht0 : ∀ t, ((H ^ 2 * conformalTime H t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro t
    apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (pow_ne_zero 2 hH.ne') (pow_ne_zero 2 (ne_of_lt (time_identity H hH t).1))
  constructor
  · intro hcos
    refine ⟨ha.mul hφ, ?_⟩
    intro τ hτ
    obtain ⟨t, ht⟩ := time_surjective H hH τ hτ
    have hc := hcos t
    rw [cosmic_residual H k hH φ hφ t] at hc
    have hz := (mul_eq_zero.mp hc).resolve_left (ht0 t)
    rw [ht] at hz
    rw [rescaled_residual H k hH φ hφ τ hτ, hz, mul_zero]
  · intro hu t
    rw [cosmic_residual H k hH φ hφ t]
    have hz := hu.2 (conformalTime H t) (time_identity H hH t).1
    rw [rescaled_residual H k hH φ hφ _ (time_identity H hH t).1] at hz
    rw [(mul_eq_zero.mp hz).resolve_left (ha0 _ (time_identity H hH t).1), mul_zero]

private noncomputable def displayedMode (k : ℝ) (A B : ℂ) (τ : ℝ) : ℂ :=
  A * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
      (1 - Complex.I / ((k : ℂ) * (τ : ℂ))) +
    B * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
      (1 + Complex.I / ((k : ℂ) * (τ : ℂ)))

private lemma displayedMode_eq (k : ℝ) : displayedMode k = linearMode k := by
  funext A B τ
  simp only [displayedMode, linearMode, basis, Complex.ofReal_neg, mul_neg, ← neg_mul]
  ring

private def BunchDavies (k : ℝ) (u : ℝ → ℂ) : Prop :=
  Solution k u ∧
    (∀ τ ∈ Iio 0, u τ * deriv (fun s => star (u s)) τ - star (u τ) * deriv u τ = Complex.I) ∧
      Tendsto (fun τ => u τ /
        (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ))) atBot (𝓝 (1 : ℂ))

/-- **Freezing of superhorizon modes in de Sitter space.** Let `H > 0`, `k > 0`, and
`a τ = -1 / (H * τ)` for `τ < 0`. Use cosmic time `τ(t) = -exp (-H * t) / H`, so
`a (τ(t)) = exp (H * t)`, and write `u = a * φ`. Classical conformal-time solutions are
complex-valued functions twice continuously differentiable on `(-∞, 0)`. Then:

1. For every such `φ`, the cosmic-time equation
   `φ̈ + 3 * H * φ̇ + (k ^ 2 / a ^ 2) * φ = 0` is equivalent to
   `u'' + (k ^ 2 - 2 / τ ^ 2) * u = 0` on `τ < 0`.
2. Every classical solution is
   `A * exp (-i * k * τ) * (1 - i / (k * τ)) +
    B * exp (i * k * τ) * (1 + i / (k * τ))`, with unique complex coefficients `A, B`;
   conversely, these expressions are classical solutions.
3. There is exactly one solution on `(-∞, 0)` satisfying
   `u * (conj u)' - conj u * u' = i` and whose ratio to
   `exp (-i * k * τ) / sqrt (2 * k)` tends to `1` as `τ → -∞`:
   the Bunch–Davies mode with `A = 1 / sqrt (2 * k)` and `B = 0`.
4. For this mode, `‖φ τ‖ ^ 2 = H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)`.
   As `τ → 0⁻`, this tends to `H ^ 2 / (2 * k ^ 3)`, and
   `k ^ 3 * ‖φ τ‖ ^ 2 / (2 * π ^ 2)` tends to `(H / (2 * π)) ^ 2`, independent of `k`.
   The superhorizon limit means `k / (a * H) = -k * τ → 0` through positive values.

All function equalities and uniqueness assertions concern `τ < 0` only; arbitrary values
outside this domain are irrelevant. Derivatives are with respect to the real time argument.

Sources: D. Baumann, *TASI Lectures on Inflation*,
https://arxiv.org/abs/0907.5424v2, §12.2, Eqs. (189), (192)–(200);
T. S. Bunch and P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization
by point-splitting*, Proc. R. Soc. A 360 (1978), 117–134,
https://doi.org/10.1098/rspa.1978.0060;
L. Susskind, *The Theoretical Minimum*, Cosmology (Winter 2013), lecture 10,
https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-10. -/
public theorem freezing_superhorizon_modes (H k : ℝ) (hH : 0 < H) (hk : 0 < k) :
    let a : ℝ → ℝ := fun τ => -1 / (H * τ)
    let τOf : ℝ → ℝ := fun t => -Real.exp (-H * t) / H
    let mode : ℂ → ℂ → ℝ → ℂ := fun A B τ =>
      A * Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) *
          (1 - Complex.I / ((k : ℂ) * (τ : ℂ))) +
        B * Complex.exp (Complex.I * (k : ℂ) * (τ : ℂ)) *
          (1 + Complex.I / ((k : ℂ) * (τ : ℂ)))
    let Sol : (ℝ → ℂ) → Prop := fun u =>
      ContDiffOn ℝ 2 u (Iio 0) ∧
        ∀ τ ∈ Iio 0, deriv (deriv u) τ + ((k ^ 2 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ = 0
    let BD : (ℝ → ℂ) → Prop := fun u =>
      Sol u ∧
        (∀ τ ∈ Iio 0,
          u τ * deriv (fun s => star (u s)) τ - star (u τ) * deriv u τ = Complex.I) ∧
        Tendsto (fun τ => u τ /
          (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ)))
          atBot (𝓝 (1 : ℂ))
    let uBD : ℝ → ℂ := mode (1 / (Real.sqrt (2 * k) : ℂ)) 0
    let φBD : ℝ → ℂ := fun τ => uBD τ / (a τ : ℂ)
    let power : ℝ → ℝ := fun τ => k ^ 3 * ‖φBD τ‖ ^ 2 / (2 * Real.pi ^ 2)
    (∀ t : ℝ, τOf t < 0 ∧ a (τOf t) = Real.exp (H * t)) ∧
    (∀ φ : ℝ → ℂ, ContDiffOn ℝ 2 φ (Iio 0) →
      let φCosmic : ℝ → ℂ := fun t => φ (τOf t)
      ((∀ t : ℝ, deriv (deriv φCosmic) t + ((3 * H : ℝ) : ℂ) * deriv φCosmic t +
          ((k ^ 2 / Real.exp (H * t) ^ 2 : ℝ) : ℂ) * φCosmic t = 0) ↔
        Sol (fun τ => (a τ : ℂ) * φ τ))) ∧
    (∀ u : ℝ → ℂ,
      Sol u ↔ ∃! p : ℂ × ℂ, EqOn u (mode p.1 p.2) (Iio 0)) ∧
    (BD uBD ∧ (∀ u : ℝ → ℂ, BD u → EqOn u uBD (Iio 0)) ∧
      ∀ A B : ℂ, EqOn uBD (mode A B) (Iio 0) →
        A = 1 / (Real.sqrt (2 * k) : ℂ) ∧ B = 0) ∧
    (∀ τ ∈ Iio 0, ‖φBD τ‖ ^ 2 = H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) ∧
    Tendsto (fun τ => ‖φBD τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (H ^ 2 / (2 * k ^ 3))) ∧
    Tendsto power (𝓝[Iio 0] (0 : ℝ)) (𝓝 ((H / (2 * Real.pi)) ^ 2)) ∧
    (∀ τ ∈ Iio 0, 0 < k / (a τ * H) ∧ k / (a τ * H) = -k * τ) ∧
    Tendsto (fun τ => k / (a τ * H)) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  change let uBD := displayedMode k (1 / (Real.sqrt (2 * k) : ℂ)) 0
         let φBD := fun τ => uBD τ / (scale H τ : ℂ)
         (∀ t, conformalTime H t < 0 ∧ scale H (conformalTime H t) = Real.exp (H * t)) ∧
         (∀ φ, ContDiffOn ℝ 2 φ (Iio 0) →
           ((∀ t, deriv (deriv (fun s => φ (conformalTime H s))) t +
             ((3 * H : ℝ) : ℂ) * deriv (fun s => φ (conformalTime H s)) t +
             ((k ^ 2 / Real.exp (H * t) ^ 2 : ℝ) : ℂ) * φ (conformalTime H t) = 0) ↔
               Solution k (fun τ => (scale H τ : ℂ) * φ τ))) ∧
         (∀ u, Solution k u ↔ ∃! p : ℂ × ℂ, EqOn u (displayedMode k p.1 p.2) (Iio 0)) ∧
         (BunchDavies k uBD ∧ (∀ u, BunchDavies k u → EqOn u uBD (Iio 0)) ∧
           ∀ A B, EqOn uBD (displayedMode k A B) (Iio 0) →
             A = 1 / (Real.sqrt (2 * k) : ℂ) ∧ B = 0) ∧
         (∀ τ ∈ Iio 0, ‖φBD τ‖ ^ 2 = H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2)) ∧
         Tendsto (fun τ => ‖φBD τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (H ^ 2 / (2 * k ^ 3))) ∧
         Tendsto (fun τ => k ^ 3 * ‖φBD τ‖ ^ 2 / (2 * Real.pi ^ 2))
           (𝓝[Iio 0] (0 : ℝ)) (𝓝 ((H / (2 * Real.pi)) ^ 2)) ∧
         (∀ τ ∈ Iio 0, 0 < k / (scale H τ * H) ∧ k / (scale H τ * H) = -k * τ) ∧
         Tendsto (fun τ => k / (scale H τ * H)) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (0 : ℝ))
  rw [displayedMode_eq]
  dsimp only
  let c : ℂ := 1 / (Real.sqrt (2 * k) : ℂ)
  let u : ℝ → ℂ := linearMode k c 0
  let φ : ℝ → ℂ := fun τ => u τ / (scale H τ : ℂ)
  have hamplitude : ∀ τ ∈ Iio 0, ‖φ τ‖ ^ 2 =
      H ^ 2 / (2 * k ^ 3) * (1 + k ^ 2 * τ ^ 2) := by
    intro τ hτ
    simpa only [φ, u, c, linearMode, zero_mul, add_zero] using amplitude_identity H k τ hH hk hτ
  have hlimits := freezing_limits H k hk φ hamplitude
  refine ⟨time_identity H hH, fun φ hφ => cosmic_equivalence H k hH φ hφ,
    classification k hk.ne', ?_, hamplitude, hlimits.1, hlimits.2,
    fun τ hτ => ratio_identity H k τ hH hk hτ, ratio_limit H k hH hk⟩
  refine ⟨⟨linearMode_solution k hk.ne' c 0, canonical_normalization k hk, bd_asymptotic k hk⟩,
    ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, _⟩ := (classification k hk.ne' v).mp hv.1
    have heq : (fun τ => v τ /
        (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ))) =ᶠ[atBot]
        (fun τ => linearMode k p.1 p.2 τ /
          (Complex.exp (-Complex.I * (k : ℂ) * (τ : ℂ)) / (Real.sqrt (2 * k) : ℂ))) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with τ hτ
      rw [hp hτ]
    obtain ⟨hA, hB⟩ := asymptotic_coefficients k hk p.1 p.2 (hv.2.2.congr' heq)
    simpa only [hA, hB] using hp
  · intro A B hAB
    obtain ⟨p, _, huniq⟩ := (classification k hk.ne' u).mp (linearMode_solution k hk.ne' c 0)
    have h1 := huniq (c, 0) (fun _ _ => rfl)
    have h2 := huniq (A, B) hAB
    exact Prod.mk.inj (h2.trans h1.symm)

end MathlibExt.Physics
