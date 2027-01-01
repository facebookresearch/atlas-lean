/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.Analysis.SpecialFunctions.Gamma.Digamma
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.LFunctionLeft
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.PolyaVinogradov
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Logarithmic derivatives of Dirichlet `L`-functions and of `Γ`

A bound for the digamma function on the strip `1 ≤ re s ≤ 2`, and a bound from the functional
equation for `L'(1 - s, χ) / L(1 - s, χ)` on the line `re s = 3 / 2`, for nontrivial characters
to prime moduli.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite

/-- A term of the digamma series at `w` with `2 ≤ re w ≤ 3`:
`‖1 / (j + 1) - 1 / (j + w)‖ ≤ 2 A / ((j + 1) (j + A))` with `A = |im w| + 2`. -/
private lemma norm_digammaSeriesTerm_le {w : ℂ} (hw2 : 2 ≤ w.re) (hw3 : w.re ≤ 3) (j : ℕ) :
    ‖Complex.digammaSeriesTerm j w‖ ≤
      2 * (|w.im| + 2) / (((j : ℝ) + 1) * ((j : ℝ) + (|w.im| + 2))) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjw : (j : ℂ) + w ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hj1c : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have heq : Complex.digammaSeriesTerm j w = (w - 1) / (((j : ℂ) + 1) * ((j : ℂ) + w)) := by
    unfold Complex.digammaSeriesTerm
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have h1 : ‖w - 1‖ ≤ |w.im| + 2 := by
    have := Complex.norm_le_abs_re_add_abs_im (w - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at this
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  have h2 : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  have h3 : (j : ℝ) + (|w.im| + 2) ≤ 2 * ‖(j : ℂ) + w‖ := by
    have hre := Complex.re_le_norm ((j : ℂ) + w)
    have him := Complex.abs_im_le_norm ((j : ℂ) + w)
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
      zero_add] at hre him
    linarith
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 := mul_le_mul_of_nonneg_right h1
    (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) * ((j : ℝ) + (|w.im| + 2)))
  have e2 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (|w.im| + 2) * ((j : ℝ) + 1))
  nlinarith [e1, e2]

private lemma sum_Ico_inv_sub {N K : ℕ} (h : N ≤ K) :
    ∑ j ∈ Finset.Ico N K, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 / N - 1 / K := by
  have h' := Finset.sum_Ico_sub (fun j : ℕ => 1 / (j : ℝ)) h
  push_cast at h'
  rw [← neg_sub (1 / (K : ℝ)), ← h', ← Finset.sum_neg_distrib]
  simp

/-- For `A ≥ 2` and every natural `M`, `∑_{j < M} 2 A / ((j + 1) (j + A)) ≤ 4 + 2 log (A + 1)`. -/
private lemma sum_majorant_le {A : ℝ} (hA : 2 ≤ A) (M : ℕ) :
    ∑ j ∈ Finset.range M, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) ≤ 4 + 2 * Real.log (A + 1) := by
  set N := ⌈A⌉₊ with hNdef
  have hN : A ≤ N := Nat.le_ceil A
  have hN1 : (N : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hNpos : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hf0 : ∀ j : ℕ, 0 ≤ 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) := fun j => by positivity
  have hfirst : ∑ j ∈ Finset.range N, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) ≤
      2 * (1 + Real.log N) := by
    calc ∑ j ∈ Finset.range N, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A))
        ≤ ∑ j ∈ Finset.range N, 2 * ((j : ℝ) + 1)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
      _ = 2 * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum]
          simp [harmonic]
      _ ≤ 2 * (1 + Real.log N) := by
          gcongr
          exact harmonic_le_one_add_log N
  have hsecond : ∀ K : ℕ, N ≤ K →
      ∑ j ∈ Finset.Ico N K, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) ≤ 2 := by
    intro K hK
    calc ∑ j ∈ Finset.Ico N K, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A))
        ≤ ∑ j ∈ Finset.Ico N K, 2 * A * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ j := by
            have := (Finset.mem_Ico.mp hj).1
            exact_mod_cast hNpos.trans this
          have he : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
            field_simp
            ring
          rw [he, mul_one_div]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
      _ = 2 * A * (1 / N - 1 / K) := by rw [← Finset.mul_sum, sum_Ico_inv_sub hK]
      _ ≤ 2 * A * (1 / N) := by
          have : (0 : ℝ) ≤ 1 / K := by positivity
          nlinarith
      _ ≤ 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  calc ∑ j ∈ Finset.range M, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A))
      ≤ ∑ j ∈ Finset.range (max M N), 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          fun j _ _ => hf0 j
    _ = ∑ j ∈ Finset.range N, 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) +
          ∑ j ∈ Finset.Ico N (max M N), 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) :=
        (Finset.sum_range_add_sum_Ico _ (le_max_right _ _)).symm
    _ ≤ 2 * (1 + Real.log N) + 2 := add_le_add hfirst (hsecond _ (le_max_right _ _))
    _ ≤ 4 + 2 * Real.log (A + 1) := by
        have : Real.log N ≤ Real.log (A + 1) :=
          Real.log_le_log (by exact_mod_cast hNpos) hN1.le
        linarith

/-- **Digamma on the strip `1 ≤ re s ≤ 2`.** There is `C > 0` such that for every `s` with
`1 ≤ re s ≤ 2`, `‖ψ(s)‖ ≤ C log (|im s| + 2)`. -/
theorem norm_digamma_le : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 →
    ‖Complex.digamma s‖ ≤ C * Real.log (|s.im| + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(7 + 2 * Real.log 2) / Real.log 2 + 2, by positivity, fun s hs1 hs2 => ?_⟩
  set A := |s.im| + 2 with hAdef
  have hA : 2 ≤ A := by linarith [abs_nonneg s.im]
  have hsn : ∀ m : ℕ, s ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrec := Complex.digamma_apply_add_one s hsn
  have hser := Complex.hasSum_digamma_series (s + 1) (by simp; linarith)
  have hψ : Complex.digamma s = (∑' j, Complex.digammaSeriesTerm j (s + 1)) -
      (Real.eulerMascheroniConstant : ℂ) - s⁻¹ := by
    rw [hser.tsum_eq, hrec]
    ring
  have hterm : ∀ j : ℕ, ‖Complex.digammaSeriesTerm j (s + 1)‖ ≤
      2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) := by
    intro j
    have h := norm_digammaSeriesTerm_le (w := s + 1) (by simp; linarith) (by simp; linarith) j
    simpa [hAdef] using h
  have hf0 : ∀ j : ℕ, 0 ≤ 2 * A / (((j : ℝ) + 1) * ((j : ℝ) + A)) := fun j => by positivity
  have hsumf := summable_of_sum_range_le hf0 (sum_majorant_le hA)
  have hS : ‖∑' j, Complex.digammaSeriesTerm j (s + 1)‖ ≤ 4 + 2 * Real.log (A + 1) :=
    (tsum_of_norm_bounded hsumf.hasSum hterm).trans
      (Real.tsum_le_of_sum_range_le hf0 (sum_majorant_le hA))
  have hinv : ‖s⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hs1.trans (Complex.re_le_norm s))
  have hγ : ‖(Real.eulerMascheroniConstant : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlogA : Real.log (A + 1) ≤ Real.log 2 + Real.log A := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlA : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) hA
  rw [hψ]
  have hn : ‖(∑' j, Complex.digammaSeriesTerm j (s + 1)) - (Real.eulerMascheroniConstant : ℂ) -
      s⁻¹‖ ≤ (4 + 2 * Real.log (A + 1)) + 1 + 1 :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hS hγ)) hinv)
  refine hn.trans ?_
  have hc : 7 + 2 * Real.log 2 ≤ (7 + 2 * Real.log 2) / Real.log 2 * Real.log A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlA (by positivity)
  nlinarith

/-- **A bound from the functional equation in logarithmic form.** For a nontrivial character `χ`
modulo a prime `r` and `re s = 3 / 2`, `L(1 - s, χ) ≠ 0` and
`‖L'(1 - s, χ) / L(1 - s, χ)‖ ≤ log r + log (2 π) + π / 2 + ‖ψ(s)‖ + ‖L'(s, χ⁻¹) / L(s, χ⁻¹)‖`. -/
theorem logDeriv_LFunction_one_sub_le {r : ℕ} [NeZero r] (hr : r.Prime)
    {χ : DirichletCharacter ℂ r} (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 3 / 2) :
    χ.LFunction (1 - s) ≠ 0 ∧
      ‖deriv χ.LFunction (1 - s) / χ.LFunction (1 - s)‖ ≤
        Real.log r + Real.log (2 * Real.pi) + Real.pi / 2 + ‖Complex.digamma s‖ +
          ‖deriv χ⁻¹.LFunction s / χ⁻¹.LFunction s‖ := by
  classical
  have hprim := isPrimitive_of_prime_of_ne_one hr hχ
  have : Fact r.Prime := ⟨hr⟩
  have hχ0 : χ 0 = 0 := MulChar.map_nonunit χ not_isUnit_zero
  set τ := gaussSum χ ZMod.stdAddChar with hτ
  set a := χ⁻¹ (-1) with ha
  set T : ℂ → ℂ := fun z => a * Complex.exp (Real.pi * Complex.I * z / 2) +
    Complex.exp (-Real.pi * Complex.I * z / 2) with hT
  set f₄ : ℂ → ℂ := fun z => τ * χ⁻¹.LFunction z with hf₄
  set F : ℂ → ℂ := fun z => (r : ℂ) ^ (z - 1) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z *
    f₄ z * T z with hF
  have hsre0 : 0 < s.re := by rw [hs]; norm_num
  have hFE : ∀ z : ℂ, 0 < z.re → χ.LFunction (1 - z) = F z := fun z hz =>
    LFunction_one_sub_eq hprim hχ0 hz
  -- the factors at `s` are nonzero and differentiable
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have h2pi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast h2pi0.ne'
  have hsn : ∀ m : ℕ, s ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsn
  have hτ0 : τ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by simp [hr.ne_zero]) hχ
    (ZMod.isPrimitive_stdAddChar r)
  have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hL0 : χ⁻¹.LFunction s ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _
    (Or.inl hχinv) (by rw [hs]; norm_num)
  have hf₄0 : f₄ s ≠ 0 := mul_ne_zero hτ0 hL0
  -- the trigonometric factor
  set E := Complex.exp (Real.pi * Complex.I * s / 2) with hE
  set Ei := Complex.exp (-Real.pi * Complex.I * s / 2) with hEi
  have hEEi : E * Ei = 1 := by
    rw [hE, hEi, ← Complex.exp_add, show (Real.pi : ℂ) * Complex.I * s / 2 +
      -Real.pi * Complex.I * s / 2 = 0 by ring, Complex.exp_zero]
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have ha2 : a * a = 1 := by
    rw [ha, ← map_mul, neg_mul_neg, one_mul, map_one]
  have haim : a.im = 0 := by
    rcases mul_self_eq_one_iff.mp ha2 with h | h <;> rw [h] <;> simp
  have hEE : E * E = Complex.exp (Real.pi * Complex.I * s) := by
    rw [hE, ← Complex.exp_add]
    ring_nf
  have hEEre : (E * E).re = 0 := by
    rw [hEE, Complex.exp_re]
    have him : (Real.pi * Complex.I * s).im = Real.pi * s.re := by simp
    rw [him, hs, show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero, mul_zero]
  set w := a * (E * E) with hw
  have hwre : w.re = 0 := by
    rw [hw, Complex.mul_re, hEEre, haim]
    ring
  have hTs : T s = (w + 1) * Ei := by
    rw [hT, hw]
    simp only
    rw [← hE, ← hEi]
    linear_combination (-(a * E)) * hEEi
  have hw1 : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hwre] at this
  have hT0 : T s ≠ 0 := by
    rw [hTs]
    exact mul_ne_zero hw1 (Complex.exp_ne_zero _)
  have hd₁ : HasDerivAt (fun z : ℂ => Real.pi * Complex.I * z / 2) (Real.pi * Complex.I / 2) s := by
    have := ((hasDerivAt_id' s).const_mul ((Real.pi : ℂ) * Complex.I)).div_const 2
    simpa using this
  have hd₂ : HasDerivAt (fun z : ℂ => -Real.pi * Complex.I * z / 2)
      (-Real.pi * Complex.I / 2) s := by
    have := ((hasDerivAt_id' s).const_mul (-(Real.pi : ℂ) * Complex.I)).div_const 2
    simpa using this
  have hdT : HasDerivAt T (a * (E * (Real.pi * Complex.I / 2)) +
      Ei * (-Real.pi * Complex.I / 2)) s :=
    (hd₁.cexp.const_mul a).add hd₂.cexp
  have hlogT : ‖logDeriv T s‖ = Real.pi / 2 := by
    rw [logDeriv_apply, hdT.deriv, hTs]
    have hnum : a * (E * (Real.pi * Complex.I / 2)) + Ei * (-Real.pi * Complex.I / 2) =
        (Real.pi * Complex.I / 2) * ((w - 1) * Ei) := by
      rw [hw]
      linear_combination (-((Real.pi * Complex.I / 2) * (a * E))) * hEEi
    have hn1 : ‖w - 1‖ = ‖w + 1‖ := by
      have h1 : ‖w - 1‖ ^ 2 = ‖w + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [hwre]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
    rw [hnum, mul_div_assoc, mul_div_mul_right _ _ (Complex.exp_ne_zero _), norm_mul, norm_div,
      norm_div, hn1, div_self (norm_ne_zero_iff.mpr hw1), mul_one, norm_mul, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    norm_num
  -- differentiability of the factors
  have hD₁ : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) ^ (z - 1)) s :=
    (differentiableAt_id.sub_const 1).const_cpow (Or.inl hr0)
  have hD₂ : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl h2pi)
  have hD₃ : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hsn
  have hD₄ : DifferentiableAt ℂ f₄ s :=
    ((DirichletCharacter.differentiable_LFunction hχinv) s).const_mul τ
  have hD₅ : DifferentiableAt ℂ T s := hdT.differentiableAt
  -- logarithmic derivatives of the factors
  have hne1 : (r : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hr0 h.1
  have hne2 : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => h2pi h.1
  have hl₁ : logDeriv (fun z : ℂ => (r : ℂ) ^ (z - 1)) s = Real.log r := by
    have h := ((hasDerivAt_id' s).sub_const 1).const_cpow (c := (r : ℂ)) (Or.inl hr0)
    rw [logDeriv_apply, h.deriv]
    field_simp
    exact Complex.natCast_log.symm
  have hl₂ : logDeriv (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s =
      -(Real.log (2 * Real.pi) : ℂ) := by
    have h : HasDerivAt (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z))
        ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.log (2 * (Real.pi : ℂ)) * (-1)) s :=
      (hasDerivAt_id' s).neg.const_cpow (Or.inl h2pi)
    rw [logDeriv_apply, h.deriv]
    field_simp
    rw [Complex.ofReal_log h2pi0.le]
    push_cast
    ring
  have hl₃ : logDeriv Complex.Gamma s = Complex.digamma s := rfl
  have hl₄ : logDeriv f₄ s = deriv χ⁻¹.LFunction s / χ⁻¹.LFunction s := by
    rw [hf₄, logDeriv_const_mul s τ hτ0, logDeriv_apply]
  have e1 := logDeriv_fun_mul (f := fun z : ℂ => (r : ℂ) ^ (z - 1))
    (g := fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s hne1 hne2 hD₁ hD₂
  have e2 := logDeriv_fun_mul
    (f := fun z : ℂ => (r : ℂ) ^ (z - 1) * (2 * (Real.pi : ℂ)) ^ (-z))
    (g := Complex.Gamma) s (mul_ne_zero hne1 hne2) hΓ (hD₁.mul hD₂) hD₃
  have e3 := logDeriv_fun_mul
    (f := fun z : ℂ => (r : ℂ) ^ (z - 1) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z)
    (g := f₄) s (mul_ne_zero (mul_ne_zero hne1 hne2) hΓ) hf₄0 ((hD₁.mul hD₂).mul hD₃) hD₄
  have e4 := logDeriv_fun_mul
    (f := fun z : ℂ => (r : ℂ) ^ (z - 1) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * f₄ z)
    (g := T) s (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hΓ) hf₄0) hT0
    (((hD₁.mul hD₂).mul hD₃).mul hD₄) hD₅
  beta_reduce at e1 e2 e3 e4
  have hlogF : logDeriv F s = (Real.log r : ℂ) + -(Real.log (2 * Real.pi) : ℂ) +
      Complex.digamma s + deriv χ⁻¹.LFunction s / χ⁻¹.LFunction s + logDeriv T s := by
    rw [hF, e4, e3, e2, e1, hl₁, hl₂, hl₃, hl₄]
  -- `L(1 - z, χ) = F z` near `s`
  have hev : (fun z => χ.LFunction (1 - z)) =ᶠ[nhds s] F := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsre0] with z hz
    exact hFE z hz
  have hchain : HasDerivAt (fun z => χ.LFunction (1 - z)) (deriv χ.LFunction (1 - s) * (-1)) s :=
    ((DirichletCharacter.differentiable_LFunction hχ) (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_sub 1)
  have hderivF : deriv F s = -deriv χ.LFunction (1 - s) := by
    rw [← hev.deriv_eq, hchain.deriv]
    ring
  have hval : χ.LFunction (1 - s) = F s := hFE s hsre0
  have hLne : χ.LFunction (1 - s) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hΓ) hf₄0) hT0
  refine ⟨hLne, ?_⟩
  have hkey : deriv χ.LFunction (1 - s) / χ.LFunction (1 - s) = -logDeriv F s := by
    rw [logDeriv_apply, hderivF, hval]
    ring
  rw [hkey, norm_neg, hlogF]
  have hlr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hl2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have n1 : ‖(Real.log r : ℂ)‖ = Real.log r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlr]
  have n2 : ‖-(Real.log (2 * Real.pi) : ℂ)‖ = Real.log (2 * Real.pi) := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl2pi]
  have k1 := norm_add_le ((Real.log r : ℂ) + -(Real.log (2 * Real.pi) : ℂ) + Complex.digamma s +
    deriv χ⁻¹.LFunction s / χ⁻¹.LFunction s) (logDeriv T s)
  have k2 := norm_add_le ((Real.log r : ℂ) + -(Real.log (2 * Real.pi) : ℂ) + Complex.digamma s)
    (deriv χ⁻¹.LFunction s / χ⁻¹.LFunction s)
  have k3 := norm_add_le ((Real.log r : ℂ) + -(Real.log (2 * Real.pi) : ℂ)) (Complex.digamma s)
  have k4 := norm_add_le (Real.log r : ℂ) (-(Real.log (2 * Real.pi) : ℂ))
  rw [n1, n2] at k4
  rw [hlogT] at k1
  linarith

end MathlibExt.NumberTheory.TotientEqSigmaInfinite
