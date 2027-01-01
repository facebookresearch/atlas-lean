/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAux
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAuxSmooth
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier decay of smoothings of the squared exponential sum

Let $W$ be a finite set of reals contained in an interval of length $T$, let $1 \le H$ and
$1 \le B \le T$, and let $f(u) = \psi_1(u) \tilde R(u)^2$, where $\tilde R$ is the smoothed
exponential sum of width $H$ and scale $B$ and $\psi_1$ is the bump equal to $1$ on
$[1/16, 16]$. This file proves the estimate behind
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Lemma 8.4)][guth2024largevalues]:

* $\tilde R^2 = g * k$ with $k(x) = B \beta(Bx/H)$ and $g = \psi_2 |R_W|^2$, so that
  $(\tilde R^2)^{(a)} = g * k^{(a)}$ and $|(\tilde R^2)^{(a)}| \le |W|^2 \int |k^{(a)}|
  = |W|^2 (B/H)^a H \int |\beta^{(a)}|$; by the Leibniz rule
  $|f^{(j)}| \le Q_j H B^j |W|^2$;
* $f(1) \ge B |W|^2 / (2T)$, because $|R_W(v)|^2 \ge |W|^2/2$ for $1 \le v \le 1 + 1/T$;
* hence $(2\pi|\xi|)^j |\hat f(\xi)| \le 32 \sup |f^{(j)}| \le 64 Q_j H T^j \sup f$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory ContinuousLinearMap
open scoped ContDiff FourierTransform Real Convolution

/-! ### Derivatives of convolutions -/

private theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem iteratedDeriv_convolution {g k : ℝ → ℝ} (hg : LocallyIntegrable g)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) (n : ℕ) :
    iteratedDeriv n (g ⋆[lsmul ℝ ℝ, volume] k) = g ⋆[lsmul ℝ ℝ, volume] iteratedDeriv n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (g ⋆[lsmul ℝ ℝ, volume] k) = g ⋆[lsmul ℝ ℝ, volume] deriv k := by
      ext x
      exact (hkc.hasDerivAt_convolution_right (lsmul ℝ ℝ) hg (hk.of_le (by simp)) x).deriv
    rw [hd]
    exact ih (contDiff_infty_iff_deriv.1 hk).2 hkc.deriv

private theorem abs_convolution_le {g κ : ℝ → ℝ} {M : ℝ} (hg : Continuous g)
    (hgb : ∀ x, |g x| ≤ M) (hκ : Continuous κ) (hκc : HasCompactSupport κ) (u : ℝ) :
    |(g ⋆[lsmul ℝ ℝ, volume] κ) u| ≤ M * ∫ x, |κ x| := by
  rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  have hκu : Continuous fun t => κ (u - t) := hκ.comp (continuous_const.sub continuous_id)
  have hκuc : HasCompactSupport fun t => κ (u - t) :=
    hκc.comp_homeomorph (Homeomorph.subLeft u)
  have i1 : Integrable fun t => g t * κ (u - t) :=
    (hg.mul hκu).integrable_of_hasCompactSupport hκuc.mul_left
  have i2 : Integrable fun t => M * |κ (u - t)| :=
    (hκu.integrable_of_hasCompactSupport hκuc).abs.const_mul M
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ t, |g t * κ (u - t)| ≤ ∫ t, M * |κ (u - t)| := by
        refine integral_mono i1.abs i2 fun t => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hgb t) (abs_nonneg _)
    _ = M * ∫ x, |κ x| := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun x => |κ x|) volume u]

/-! ### The smoothed square as a convolution -/

private theorem smoothedSq_eq_convolution (W : Finset ℝ) {H B : ℝ} (hB : 0 ≤ B) :
    (fun u => smoothedExpSum W H B u ^ 2) =
      weightedSq W ⋆[lsmul ℝ ℝ, volume] smoothKernel H B := by
  ext u
  rw [smoothedExpSum_sq W hB u, convolution_def]
  congr 1
  ext v
  simp only [lsmul_apply, smul_eq_mul]
  ring

private theorem smoothKernel_eq_comp (H B : ℝ) :
    smoothKernel H B = fun x => B * symBump (B / H * x) := by
  ext x
  unfold smoothKernel
  ring_nf

-- `∫ |k^{(a)}| = (B/H)^a H ∫ |β^{(a)}|`.
private theorem integral_abs_iteratedDeriv_smoothKernel {H B : ℝ} (hH : 0 < H) (hB : 0 < B)
    (a : ℕ) :
    ∫ x, |iteratedDeriv a (smoothKernel H B) x| =
      (B / H) ^ a * H * ∫ x, |iteratedDeriv a symBump x| := by
  have hc : 0 < B / H := div_pos hB hH
  have h1 : ∀ x, iteratedDeriv a (smoothKernel H B) x =
      B * ((B / H) ^ a * iteratedDeriv a symBump (B / H * x)) := by
    intro x
    rw [smoothKernel_eq_comp, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (contDiff_symBump.of_le (by simp))]
  simp_rw [h1, abs_mul, abs_of_pos hB, abs_of_pos (pow_pos hc a)]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_mul_left (fun y => |iteratedDeriv a symBump y|) (B / H),
    abs_of_pos (inv_pos.2 hc), smul_eq_mul]
  field_simp

/-! ### Derivative bounds -/

private theorem contDiff_smoothedSq (W : Finset ℝ) {H B : ℝ} (hH : 0 < H) (hB : 0 < B) :
    ContDiff ℝ ∞ fun u => smoothedExpSum W H B u ^ 2 := by
  rw [smoothedSq_eq_convolution W hB.le]
  exact HasCompactSupport.contDiff_convolution_right (n := ⊤) (lsmul ℝ ℝ)
    (hasCompactSupport_smoothKernel hH hB) (continuous_weightedSq W).locallyIntegrable
    (contDiff_smoothKernel H B)

private theorem abs_iteratedDeriv_smoothedSq_le (W : Finset ℝ) {H B : ℝ} (hH : 0 < H)
    (hB : 0 < B) (a : ℕ) (u : ℝ) :
    |iteratedDeriv a (fun u => smoothedExpSum W H B u ^ 2) u| ≤
      (W.card : ℝ) ^ 2 * ((B / H) ^ a * H * ∫ x, |iteratedDeriv a symBump x|) := by
  rw [smoothedSq_eq_convolution W hB.le, iteratedDeriv_convolution
    (continuous_weightedSq W).locallyIntegrable (contDiff_smoothKernel H B)
    (hasCompactSupport_smoothKernel hH hB), ← integral_abs_iteratedDeriv_smoothKernel hH hB]
  refine abs_convolution_le (continuous_weightedSq W) (fun x => ?_)
    ((contDiff_smoothKernel H B).continuous_iteratedDeriv a (by simp))
    (hasCompactSupport_iteratedDeriv (hasCompactSupport_smoothKernel hH hB) a) u
  rw [abs_of_nonneg (weightedSq_nonneg W x)]
  exact weightedSq_le W x

/-- **Derivatives of the localized smoothed square.** For every natural $j$ there is
$Q \ge 0$ such that for every finite set $W$ of reals, $H \ge 1$ and $B \ge 1$, the function
$f(u) = \psi_1(u) \tilde R(u)^2$ ($\psi_1$ the bump equal to $1$ on $[1/16, 16]$, $\tilde R$ the
smoothed exponential sum of width $H$ and scale $B$) satisfies
$|f^{(j)}(u)| \le Q H B^j |W|^2$ for all real $u$. -/
public theorem exists_bound_iteratedDeriv_localizedSq (j : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (W : Finset ℝ) (H B u : ℝ), 1 ≤ H → 1 ≤ B →
      |iteratedDeriv j (fun u => radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2) u| ≤
        Q * H * B ^ j * (W.card : ℝ) ^ 2 := by
  -- bounds for the derivatives of the outer bump
  have hP : ∀ i : ℕ, ∃ P : ℝ, ∀ x, |iteratedDeriv i (radialBump (1 / 16) 16) x| ≤ P := by
    intro i
    have hcs : HasCompactSupport (iteratedDeriv i (radialBump (1 / 16) 16)) := by
      refine hasCompactSupport_iteratedDeriv (HasCompactSupport.intro
        (isCompact_Icc (a := 1 / 32) (b := 32)) fun x hx => ?_) i
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact radialBump_eq_zero_of_le (by norm_num) (by linarith)
      · exact radialBump_eq_zero_of_ge (by norm_num) (by linarith)
    obtain ⟨C, hC⟩ := ((contDiff_radialBump _ _).continuous_iteratedDeriv i
      (by simp)).bounded_above_of_compact_support hcs
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  choose P hP using hP
  have hP0 : ∀ i, 0 ≤ P i := fun i => (abs_nonneg _).trans (hP i 0)
  set Mb : ℕ → ℝ := fun a => ∫ x, |iteratedDeriv a symBump x| with hMb
  have hMb0 : ∀ a, 0 ≤ Mb a := fun a => integral_nonneg fun x => abs_nonneg _
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * P i * Mb (j - i),
    Finset.sum_nonneg fun i _ => by have := hP0 i; have := hMb0 (j - i); positivity,
    fun W H B u hH hB => ?_⟩
  have hH0 : 0 < H := by linarith
  have hB0 : 0 < B := by linarith
  have hsm := contDiff_smoothedSq W hH0 hB0
  rw [show (fun u => radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2) =
      radialBump (1 / 16) 16 * fun u => smoothedExpSum W H B u ^ 2 from rfl,
    iteratedDeriv_mul ((contDiff_radialBump _ _).contDiffAt.of_le (by simp))
      (hsm.contDiffAt.of_le (by simp))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := hP i u
  have h2 := abs_iteratedDeriv_smoothedSq_le W hH0 hB0 (j - i) u
  have hBH : (B / H) ^ (j - i) ≤ B ^ j := by
    calc (B / H) ^ (j - i) ≤ B ^ (j - i) := by
          gcongr
          exact div_le_self hB0.le hH
      _ ≤ B ^ j := pow_le_pow_right₀ hB (Nat.sub_le j i)
  have hW : 0 ≤ (W.card : ℝ) ^ 2 := by positivity
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h3 : |iteratedDeriv (j - i) (fun u => smoothedExpSum W H B u ^ 2) u| ≤
      (W.card : ℝ) ^ 2 * (B ^ j * H * Mb (j - i)) := by
    refine h2.trans ?_
    gcongr
  calc (j.choose i : ℝ) * |iteratedDeriv i (radialBump (1 / 16) 16) u| *
        |iteratedDeriv (j - i) (fun u => smoothedExpSum W H B u ^ 2) u|
      ≤ (j.choose i : ℝ) * P i * ((W.card : ℝ) ^ 2 * (B ^ j * H * Mb (j - i))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h3 (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hP0 i))
    _ = (j.choose i : ℝ) * P i * Mb (j - i) * H * B ^ j * (W.card : ℝ) ^ 2 := by ring

/-! ### The value at one -/

-- `re (x ^ (iμ)) = cos (μ log x)` for `x > 0`.
private theorem re_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    ((x : ℂ) ^ (I * μ)).re = Real.cos (μ * Real.log x) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le,
    show (Real.log x : ℂ) * (I * μ) = ((μ * Real.log x : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re]

/-- **The exponential sum near one.** If $W$ is a finite set of reals contained in an interval
of length $T > 0$ and $|\log v| \le 1/T$, then $|R_W(v)|^2 \ge |W|^2/2$. -/
public theorem norm_sq_expSum_ge {W : Finset ℝ} {T T₀ v : ℝ} (hT : 0 < T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hv : 0 < v) (hlog : |Real.log v| ≤ 1 / T) :
    (W.card : ℝ) ^ 2 / 2 ≤ ‖expSum W v‖ ^ 2 := by
  have h := norm_sq_sum_cpow_eq W (fun t => t) (abs_pos.2 hv.ne')
  have hR : ‖expSum W v‖ ^ 2 = ∑ a ∈ W, ∑ b ∈ W, Real.cos ((a - b) * Real.log v) := by
    rw [show expSum W v = ∑ a ∈ W, ((|v| : ℝ) : ℂ) ^ (I * a) from rfl, h, re_sum,
      abs_of_pos hv]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [re_sum]
    exact Finset.sum_congr rfl fun b _ => re_ofReal_cpow_I_mul hv _
  rw [hR]
  have hpt : ∀ a ∈ W, ∀ b ∈ W, (1 / 2 : ℝ) ≤ Real.cos ((a - b) * Real.log v) := by
    intro a ha b hb
    have hab : |a - b| ≤ T := by
      have := hW a ha
      have := hW b hb
      simp only [Set.mem_Icc] at *
      rw [abs_le]; constructor <;> linarith
    have hx : |(a - b) * Real.log v| ≤ 1 := by
      rw [abs_mul]
      calc |a - b| * |Real.log v| ≤ T * (1 / T) :=
            mul_le_mul hab hlog (abs_nonneg _) hT.le
        _ = 1 := by field_simp
    have hc := Real.one_sub_sq_div_two_le_cos (x := (a - b) * Real.log v)
    have : ((a - b) * Real.log v) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((a - b) * Real.log v)]
    linarith
  calc (W.card : ℝ) ^ 2 / 2 = ∑ _a ∈ W, ∑ _b ∈ W, (1 / 2 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb

/-- **Lower bound for the smoothed square at one.** Let $W$ be a finite set of reals contained
in an interval of length $T \ge 1$, and let $H \ge 1$ and $0 < B \le T$. Then
$\tilde R(1)^2 \ge B |W|^2 / (2T)$, where $\tilde R$ is the smoothed exponential sum of width $H$
and scale $B$. -/
public theorem smoothedExpSum_one_sq_ge {W : Finset ℝ} {T T₀ H B : ℝ} (hT : 1 ≤ T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hH : 1 ≤ H) (hB : 0 < B) (hBT : B ≤ T) :
    B * (W.card : ℝ) ^ 2 / (2 * T) ≤ smoothedExpSum W H B 1 ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hH0 : 0 < H := by linarith
  rw [smoothedExpSum_sq W hB.le]
  set F : ℝ → ℝ := fun v => smoothKernel H B (1 - v) * weightedSq W v with hF
  have hFc : Continuous F := ((contDiff_smoothKernel H B).continuous.comp
    (continuous_const.sub continuous_id)).mul (continuous_weightedSq W)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport
    (hasCompactSupport_smoothKernel_sub hH0 hB 1).mul_right
  have hF0 : ∀ v, 0 ≤ F v := fun v =>
    mul_nonneg (smoothKernel_nonneg hB.le _) (weightedSq_nonneg W v)
  set s := Set.Icc (1 : ℝ) (1 + 1 / T)
  have hinv : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT
  have hlow : ∀ v ∈ s, B * ((W.card : ℝ) ^ 2 / 2) ≤ F v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hv
    have hk : smoothKernel H B (1 - v) = B := by
      unfold smoothKernel
      rw [symBump_eq_one, mul_one]
      rw [abs_div, abs_mul, abs_of_pos hB, abs_of_pos hH0, div_le_one hH0,
        abs_of_nonpos (by linarith)]
      calc B * -(1 - v) ≤ T * (1 / T) := by
            refine mul_le_mul hBT (by linarith) (by linarith) hT0.le
        _ = 1 := by field_simp
        _ ≤ H := hH
    have hψ : radialBump (1 / 4) 4 v = 1 :=
      radialBump_eq_one (by norm_num) (by norm_num) (by linarith) (by linarith)
    have hlog : |Real.log v| ≤ 1 / T := by
      rw [abs_of_nonneg (Real.log_nonneg hv1)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < v by linarith)]
    have hR := norm_sq_expSum_ge hT0 hW (by linarith) hlog
    simp only [hF, weightedSq, hk, hψ, one_mul]
    exact mul_le_mul_of_nonneg_left hR hB.le
  have h1 := setIntegral_ge_of_const_le_real (μ := volume) (s := s) measurableSet_Icc
    (by simp [s, Real.volume_Icc]) hlow hFi.integrableOn
  have h2 := setIntegral_le_integral (s := s) hFi (Filter.Eventually.of_forall hF0)
  rw [Real.volume_real_Icc_of_le (by linarith [show 0 ≤ 1 / T by positivity])] at h1
  have h3 : B * ((W.card : ℝ) ^ 2 / 2) * (1 + 1 / T - 1) = B * (W.card : ℝ) ^ 2 / (2 * T) := by
    field_simp
    ring
  rw [h3] at h1
  exact h1.trans h2

/-! ### Fourier decay -/

private theorem localizedSq_eq_zero (W : Finset ℝ) (H B : ℝ) {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 32 : ℝ) 32) :
    radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with hu | hu
  · rw [radialBump_eq_zero_of_le (by norm_num) (by linarith), zero_mul]
  · rw [radialBump_eq_zero_of_ge (by norm_num) (by linarith), zero_mul]

private theorem tsupport_localizedSq_subset (W : Finset ℝ) (H B : ℝ) :
    tsupport (fun u : ℝ => ((radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 : ℝ) : ℂ)) ⊆
      Set.Icc (1 / 32) 32 :=
  closure_minimal (fun u hu => by_contra fun h => hu (by
    simp only [localizedSq_eq_zero W H B h, ofReal_zero])) isClosed_Icc

/-- **Trivial bound for the Fourier transform of the localized smoothed square.** If
$f(u) = \psi_1(u) \tilde R(u)^2 \le S$ for all $u$, then $|\hat f(\xi)| \le 32 S$ for all real
$\xi$. -/
public theorem norm_fourier_localizedSq_le (W : Finset ℝ) (H B S ξ : ℝ)
    (hS : ∀ u, radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 ≤ S) :
    ‖𝓕 (fun u : ℝ => ((radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 : ℝ) : ℂ)) ξ‖ ≤
      32 * S := by
  have hf0 : ∀ u, 0 ≤ radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 := fun u =>
    mul_nonneg (radialBump_nonneg _ _ _) (sq_nonneg _)
  have hS0 : 0 ≤ S := (hf0 0).trans (hS 0)
  refine (norm_fourier_le_of_vanish (a := 1 / 32) (b := 32) (M := S) (by norm_num)
    (fun u hu => by simp only [localizedSq_eq_zero W H B hu, ofReal_zero])
    (fun u => ?_) ξ).trans ?_
  · rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 u)]
    exact hS u
  · nlinarith

/-- **Fourier decay of the localized smoothed square.** For every natural $j$ there is
$Q \ge 0$ such that for every finite set $W$ of reals, $H \ge 1$, $B \ge 1$ and real $\xi$, the
function $f(u) = \psi_1(u) \tilde R(u)^2$ satisfies
$(2\pi|\xi|)^j |\hat f(\xi)| \le 32 Q H B^j |W|^2$. -/
public theorem exists_fourier_decay_localizedSq (j : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (W : Finset ℝ) (H B ξ : ℝ), 1 ≤ H → 1 ≤ B →
      (2 * π * |ξ|) ^ j * ‖𝓕 (fun u : ℝ =>
        ((radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 : ℝ) : ℂ)) ξ‖ ≤
        32 * Q * H * B ^ j * (W.card : ℝ) ^ 2 := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound_iteratedDeriv_localizedSq j
  refine ⟨Q, hQ0, fun W H B ξ hH hB => ?_⟩
  set f : ℝ → ℝ := fun u => radialBump (1 / 16) 16 u * smoothedExpSum W H B u ^ 2 with hfdef
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_radialBump _ _).mul (contDiff_smoothedSq W (by linarith) (by linarith))
  have hFeq : (fun u : ℝ => ((f u : ℝ) : ℂ)) = ofRealLI ∘ f := rfl
  have hF : ContDiff ℝ ∞ (fun u : ℝ => ((f u : ℝ) : ℂ)) := by
    rw [hFeq]
    exact ofRealLI.contDiff.comp hf
  have hM : ∀ u, ‖iteratedDeriv j (fun u : ℝ => ((f u : ℝ) : ℂ)) u‖ ≤
      Q * H * B ^ j * (W.card : ℝ) ^ 2 := by
    intro u
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hFeq,
      LinearIsometry.norm_iteratedFDeriv_comp_left ofRealLI hf.contDiffAt (by simp),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hQ W H B u hH hB
  have h := pow_mul_norm_fourier_le hF (by norm_num) (tsupport_localizedSq_subset W H B) j hM ξ
  have hpos : 0 ≤ Q * H * B ^ j * (W.card : ℝ) ^ 2 := by
    have : 0 ≤ H := by linarith
    have : 0 ≤ B := by linarith
    positivity
  refine h.trans ?_
  nlinarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
