/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.FourierDecay
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Non-stationary phase estimates for the terms $I_m$

This file proves two estimates by repeated integration by parts that enter the analysis of the piece
$S_3$ of the cubic trace in [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Section 7)][guth2024largevalues].

* For the amplitudes $\varphi_{v_1, v_2}(u) = u^2 w(u)^2 w(v_1 u)^2 w(v_2 u)^2$ the Fourier
  transform satisfies $|\hat\varphi_{v_1, v_2}(\xi)| \ll_j |\xi|^{-j}$ uniformly in
  $v_1, v_2$, and $|\hat\varphi_{v_1, v_2}| \le 4$.
* Uniform non-stationary phase for $\hat h_t$: $|\hat h_t(\xi)| \ll_j |\xi|^{-j}$ whenever
  $|t| \le |\xi|$. Here the phase $t \log u - 2\pi \xi u$ of $\hat h_t(\xi)$ has derivative at
  least $(2\pi - 1)|\xi|$ on $[1, 2]$, so each integration by parts gains a factor $|\xi|^{-1}$;
  writing the phase as $\xi(r \log u - 2\pi u)$ with $r = t/\xi \in [-1, 1]$, the amplitudes
  produced by the integrations by parts depend smoothly on $(r, u)$, which makes the bounds
  uniform.

Both rest on partial derivatives in the last variable of smooth functions of two variables:
these are again smooth, and they are bounded when the function has compact support.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Filter Topology
open scoped ContDiff FourierTransform Real

/-! ### Partial derivatives in the last variable -/

-- The derivative of `G` in its last variable.
private noncomputable def pderiv {E : Type*} (G : E × ℝ → ℂ) (p : E × ℝ) : ℂ :=
  deriv (fun u => G (p.1, u)) p.2

section Partial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pderiv_eq_fderiv {G : E × ℝ → ℂ} (hG : Differentiable ℝ G) (p : E × ℝ) :
    pderiv G p = fderiv ℝ G p (0, 1) := by
  have h1 : HasDerivAt (fun u : ℝ => ((p.1, u) : E × ℝ)) ((0 : E), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hG (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

private theorem contDiff_pderiv {G : E × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (pderiv G) := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  rw [show pderiv G = fun p => fderiv ℝ G p (0, 1) from funext (pderiv_eq_fderiv hd)]
  exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem contDiff_pderiv_iterate {G : E × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (k : ℕ) :
    ContDiff ℝ ∞ (pderiv^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_pderiv ih

-- The partial derivative vanishes where the function vanishes near the point.
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pderiv_ne_zero {G : E × ℝ → ℂ} {S : Set E} {a b : ℝ}
    (hG : ∀ p u, G (p, u) ≠ 0 → p ∈ S ∧ u ∈ Set.Icc a b) :
    ∀ p u, pderiv G (p, u) ≠ 0 → p ∈ S ∧ u ∈ Set.Icc a b := by
  intro p u h
  by_contra hc
  apply h
  simp only [pderiv]
  rcases not_and_or.mp hc with hp | hu
  · have : (fun u' => G (p, u')) = fun _ => 0 := funext fun u' => by
      by_contra h'
      exact hp (hG p u' h').1
    rw [this, deriv_const]
  · have : (fun u' => G (p, u')) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu] with u' hu'
      by_contra h'
      exact hu' (hG p u' h').2
    rw [this.deriv_eq, deriv_const]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pderiv_iterate_ne_zero {G : E × ℝ → ℂ} {S : Set E} {a b : ℝ}
    (hG : ∀ p u, G (p, u) ≠ 0 → p ∈ S ∧ u ∈ Set.Icc a b) (k : ℕ) :
    ∀ p u, (pderiv^[k] G) (p, u) ≠ 0 → p ∈ S ∧ u ∈ Set.Icc a b := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact pderiv_ne_zero ih

-- Iterated derivatives in the last variable are iterated partial derivatives.
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem iteratedDeriv_eq_pderiv_iterate (k : ℕ) :
    ∀ G : E × ℝ → ℂ, ∀ p u, iteratedDeriv k (fun u => G (p, u)) u = (pderiv^[k] G) (p, u) := by
  induction k with
  | zero => intro G p u; simp
  | succ k ih =>
    intro G p u
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih (pderiv G) p u

-- A continuous function with compact support in `S × [a, b]` is bounded.
omit [NormedSpace ℝ E] in
private theorem exists_bound_of_support {G : E × ℝ → ℂ} (hG : Continuous G) {S : Set E}
    (hS : IsCompact S) {a b : ℝ} (hsupp : ∀ p u, G (p, u) ≠ 0 → p ∈ S ∧ u ∈ Set.Icc a b) :
    ∃ B : ℝ, ∀ p u, ‖G (p, u)‖ ≤ B := by
  have hc : HasCompactSupport G := by
    refine HasCompactSupport.intro (hS.prod (isCompact_Icc (a := a) (b := b))) fun q hq => ?_
    by_contra h
    exact hq ⟨(hsupp q.1 q.2 h).1, (hsupp q.1 q.2 h).2⟩
  obtain ⟨B, hB⟩ := hG.bounded_above_of_compact_support hc
  exact ⟨B, fun p u => hB (p, u)⟩

end Partial

/-! ### Fourier transforms of functions supported in an interval -/

-- The decay bound of `FourierDecay` for a function that vanishes outside `[a, b]`.
private theorem pow_mul_norm_fourier_le' {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a b M : ℝ}
    (hab : a ≤ b) (hsupp : ∀ u ∉ Set.Icc a b, f u = 0) (j : ℕ)
    (hM : ∀ u, ‖iteratedDeriv j f u‖ ≤ M) (ξ : ℝ) :
    (2 * π * |ξ|) ^ j * ‖𝓕 f ξ‖ ≤ M * (b - a) := by
  have hts : tsupport f ⊆ Set.Icc a b :=
    closure_minimal (fun _ hx => by_contra fun h => hx (hsupp _ h)) isClosed_Icc
  exact pow_mul_norm_fourier_le hf hab hts j hM ξ

-- The multiplied form with `|ξ|^j` in place of `(2π|ξ|)^j`.
private theorem norm_fourier_mul_pow_le {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (hsupp : ∀ u ∉ Set.Icc (1 : ℝ) 2, f u = 0) (j : ℕ)
    (hM : ∀ u, ‖iteratedDeriv j f u‖ ≤ M) (ξ : ℝ) :
    ‖𝓕 f ξ‖ * |ξ| ^ j ≤ M := by
  have h := pow_mul_norm_fourier_le' hf (by norm_num : (1 : ℝ) ≤ 2) hsupp j hM ξ
  rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
  refine le_trans ?_ h
  rw [mul_comm]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [Real.two_le_pi])

/-! ### The amplitudes $u^2 w(u)^2 w(v_1 u)^2 w(v_2 u)^2$ -/

-- The amplitude as a function of the parameters `(v₁, v₂)` and the variable `u`.
private noncomputable def amp (q : (ℝ × ℝ) × ℝ) : ℂ :=
  ((q.2 ^ 2 * weight q.2 ^ 2 * weight (q.1.1 * q.2) ^ 2 * weight (q.1.2 * q.2) ^ 2 : ℝ) : ℂ)

private theorem contDiff_amp : ContDiff ℝ ∞ amp := by
  unfold amp
  refine ofRealCLM.contDiff.comp ?_
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.2 := contDiff_snd
  have h11 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.1 := contDiff_fst.fst
  have h12 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1.2 := contDiff_fst.snd
  exact (((h2.pow 2).mul ((contDiff_weight.comp h2).pow 2)).mul
    ((contDiff_weight.comp (h11.mul h2)).pow 2)).mul ((contDiff_weight.comp (h12.mul h2)).pow 2)

private theorem mem_of_weight_mul_ne_zero {v u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2)
    (h : weight (v * u) ≠ 0) : v ∈ Set.Icc (1 / 2 : ℝ) 2 := by
  have hvu : v * u ∈ Set.Icc (1 : ℝ) 2 := by
    by_contra hc
    exact h (weight_eq_zero_of_notMem hc)
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨h1, h2⟩ := hvu
  constructor <;> nlinarith

private theorem amp_ne_zero {v : ℝ × ℝ} {u : ℝ} (h : amp (v, u) ≠ 0) :
    v ∈ Set.Icc (1 / 2 : ℝ) 2 ×ˢ Set.Icc (1 / 2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2 := by
  simp only [amp, ne_eq, ofReal_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    not_or] at h
  obtain ⟨⟨⟨-, hw⟩, hw₁⟩, hw₂⟩ := h
  have hu : u ∈ Set.Icc (1 : ℝ) 2 := by
    by_contra hc
    exact hw (weight_eq_zero_of_notMem hc)
  exact ⟨⟨mem_of_weight_mul_ne_zero hu hw₁, mem_of_weight_mul_ne_zero hu hw₂⟩, hu⟩

/-- **Decay of the Fourier transforms of the amplitudes.** For every $j \ge 0$ there is $C$
such that for all real $v_1, v_2, \xi$ the function
$\varphi_{v_1, v_2}(u) = u^2 w(u)^2 w(v_1 u)^2 w(v_2 u)^2$, with $w$ the smooth weight on
$[1, 2]$, satisfies $|\hat\varphi_{v_1, v_2}(\xi)|\, |\xi|^j \le C$. -/
public theorem exists_bound_fourier_amplitude (j : ℕ) :
    ∃ C : ℝ, ∀ v₁ v₂ ξ : ℝ,
      ‖𝓕 (fun u : ℝ => ((u ^ 2 * weight u ^ 2 * weight (v₁ * u) ^ 2 *
        weight (v₂ * u) ^ 2 : ℝ) : ℂ)) ξ‖ * |ξ| ^ j ≤ C := by
  obtain ⟨B, hB⟩ := exists_bound_of_support (contDiff_pderiv_iterate contDiff_amp j).continuous
    ((isCompact_Icc).prod isCompact_Icc)
    (pderiv_iterate_ne_zero (fun _ _ h => amp_ne_zero h) j)
  refine ⟨B, fun v₁ v₂ ξ => ?_⟩
  have hf : ContDiff ℝ ∞ fun u : ℝ => amp ((v₁, v₂), u) :=
    contDiff_amp.comp (contDiff_const.prodMk contDiff_id)
  refine norm_fourier_mul_pow_le hf (fun u hu => ?_) j (fun u => ?_) ξ
  · by_contra h
    exact hu (amp_ne_zero h).2
  · rw [iteratedDeriv_eq_pderiv_iterate j amp (v₁, v₂) u]
    exact hB _ u

/-- **Trivial bound for the Fourier transforms of the amplitudes.** For all real
$v_1, v_2, \xi$ the Fourier transform of
$\varphi_{v_1, v_2}(u) = u^2 w(u)^2 w(v_1 u)^2 w(v_2 u)^2$ at $\xi$ has absolute value at
most $4$. -/
public theorem norm_fourier_amplitude_le (v₁ v₂ ξ : ℝ) :
    ‖𝓕 (fun u : ℝ => ((u ^ 2 * weight u ^ 2 * weight (v₁ * u) ^ 2 *
      weight (v₂ * u) ^ 2 : ℝ) : ℂ)) ξ‖ ≤ 4 := by
  have h := norm_fourier_le_of_vanish (F := fun u : ℝ => amp ((v₁, v₂), u))
    (by norm_num : (1 : ℝ) ≤ 2) (fun u hu => by
      by_contra h
      exact hu (amp_ne_zero h).2) (M := 4) (fun u => ?_) ξ
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
    simpa [amp] using h
  · by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
    · simp only [amp, Complex.norm_real, Real.norm_eq_abs]
      have w0 := weight_nonneg u
      have w1 := weight_le_one u
      have a0 := weight_nonneg (v₁ * u)
      have a1 := weight_le_one (v₁ * u)
      have b0 := weight_nonneg (v₂ * u)
      have b1 := weight_le_one (v₂ * u)
      rw [abs_of_nonneg (by positivity)]
      have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
      calc u ^ 2 * weight u ^ 2 * weight (v₁ * u) ^ 2 * weight (v₂ * u) ^ 2
          ≤ 4 * 1 * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ w0 w1
            · exact pow_le_one₀ a0 a1
            · exact pow_le_one₀ b0 b1
        _ = 4 := by norm_num
    · have : amp ((v₁, v₂), u) = 0 := by
        by_contra h
        exact hu (amp_ne_zero h).2
      rw [this, norm_zero]
      norm_num

/-! ### Uniform non-stationary phase for $\hat h_t$ -/

-- A smooth cutoff in the parameter `r`: equal to `1` for `r² ≤ 3` and to `0` for `r² ≥ 4`.
private noncomputable def cut (r : ℝ) : ℝ := Real.smoothTransition (4 - r ^ 2)

private theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem cut_eq_one {r : ℝ} (hr : r ^ 2 ≤ 3) : cut r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cut_eq_zero {r : ℝ} (hr : 4 ≤ r ^ 2) : cut r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

-- The reciprocal `u / (r - 2πu)` of the derivative of the phase `r log u - 2πu`, cut off in
-- the parameter `r`.
private noncomputable def invPhase (p : ℝ × ℝ) : ℝ := cut p.1 * p.2 / (p.1 - 2 * π * p.2)

-- Multiplying by `invPhase` preserves smoothness of functions vanishing for `u ∉ [1, 2]`.
private theorem contDiff_mul_invPhase {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hsupp : ∀ r u, G (r, u) ≠ 0 → u ∈ Set.Icc (1 : ℝ) 2) :
    ContDiff ℝ ∞ fun p => G p * (invPhase p : ℂ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h1 : p.2 < 1
  · have : (fun q => G q * (invPhase q : ℂ)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h1] with q hq
      have : G q = 0 := by
        by_contra h
        exact absurd (hsupp q.1 q.2 h).1 (not_le.mpr hq)
      simp [this]
    exact contDiffAt_const.congr_of_eventuallyEq this
  by_cases h2 : 2 < p.1
  · have : (fun q => G q * (invPhase q : ℂ)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h2] with q hq
      have : cut q.1 = 0 := cut_eq_zero (by nlinarith)
      simp [invPhase, this]
    exact contDiffAt_const.congr_of_eventuallyEq this
  push Not at h1 h2
  have hden : p.1 - 2 * π * p.2 ≠ 0 := by nlinarith [Real.two_le_pi]
  have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cut q.1 * q.2) p :=
    ((contDiff_cut.comp contDiff_fst).mul contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 - 2 * π * q.2) p :=
    (contDiff_fst.sub (contDiff_const.mul contDiff_snd)).contDiffAt
  have hP : ContDiffAt ℝ ∞ invPhase p := hnum.div hd hden
  exact hG.contDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp p hP)

-- One integration by parts step: `G ↦ ∂ᵤ (G · invPhase)`.
private noncomputable def ibpStep (G : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  pderiv fun p => G p * (invPhase p : ℂ)

-- Smoothness and support of the step, for functions supported in `[-2, 2] × [1, 2]`.
private theorem ibpStep_spec {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hsupp : ∀ r u, G (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2) :
    ContDiff ℝ ∞ (ibpStep G) ∧
      ∀ r u, ibpStep G (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2 := by
  refine ⟨contDiff_pderiv (contDiff_mul_invPhase hG fun r u h => (hsupp r u h).2), ?_⟩
  exact pderiv_ne_zero fun r u h => hsupp r u (left_ne_zero_of_mul h)

private theorem ibpStep_iterate_spec {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hsupp : ∀ r u, G (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2) (k : ℕ) :
    ContDiff ℝ ∞ (ibpStep^[k] G) ∧
      ∀ r u, (ibpStep^[k] G) (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2 := by
  induction k with
  | zero => exact ⟨hG, hsupp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ibpStep_spec ih.1 ih.2

-- The oscillating factor `exp(i λ (r log u - 2πu))`.
private noncomputable def phaseExp (r lam u : ℝ) : ℂ :=
  cexp (((lam * (r * Real.log u - 2 * π * u) : ℝ) : ℂ) * I)

private theorem norm_phaseExp (r lam u : ℝ) : ‖phaseExp r lam u‖ = 1 :=
  norm_exp_ofReal_mul_I _

private theorem hasDerivAt_phaseExp (r lam : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (phaseExp r lam)
      (phaseExp r lam u * (((lam * (r * u⁻¹ - 2 * π) : ℝ) : ℂ) * I)) u := by
  have h1 : HasDerivAt (fun u => lam * (r * Real.log u - 2 * π * u))
      (lam * (r * u⁻¹ - 2 * π)) u := by
    have h := (((Real.hasDerivAt_log hu.ne').const_mul r).sub
      ((hasDerivAt_id u).const_mul (2 * π))).const_mul lam
    simpa using h
  exact (h1.ofReal_comp.mul_const I).cexp

-- A function vanishing outside `[1, 2]` has the same integral over `ℝ` and over `[1/2, 3]`.
private theorem integral_eq_intervalIntegral {f : ℝ → ℂ}
    (hf : ∀ u ∉ Set.Icc (1 : ℝ) 2, f u = 0) : ∫ u, f u = ∫ u in (1 / 2 : ℝ)..3, f u := by
  rw [intervalIntegral.integral_of_le (by norm_num)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hf u fun h => hu ?_).symm
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

-- One integration by parts: `∫ G E = (i/λ) ∫ ∂ᵤ(G · invPhase) E` when `|r| ≤ 1`.
private theorem integral_mul_phaseExp_eq {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hsupp : ∀ r u, G (r, u) ≠ 0 → u ∈ Set.Icc (1 : ℝ) 2) {r : ℝ} (hr : |r| ≤ 1) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∫ u, G (r, u) * phaseExp r lam u = I / lam * ∫ u, ibpStep G (r, u) * phaseExp r lam u := by
  set H : ℝ × ℝ → ℂ := fun p => G p * (invPhase p : ℂ) with hH_def
  have hH : ContDiff ℝ ∞ H := contDiff_mul_invPhase hG hsupp
  set q : ℝ → ℂ := fun u => H (r, u) with hq_def
  have hqd : Differentiable ℝ q :=
    (hH.differentiable (by simp)).comp ((differentiable_const r).prodMk differentiable_id)
  have hq' : ∀ u, HasDerivAt q (ibpStep G (r, u)) u := fun u => (hqd u).hasDerivAt
  have hG0 : ∀ u ∉ Set.Icc (1 : ℝ) 2, G (r, u) = 0 := fun u hu => by
    by_contra h
    exact hu (hsupp r u h)
  have hS0 : ∀ u ∉ Set.Icc (1 : ℝ) 2, ibpStep G (r, u) = 0 := fun u hu => by
    by_contra h
    exact hu ((pderiv_ne_zero (S := Set.univ) fun r u h =>
      ⟨trivial, hsupp r u (left_ne_zero_of_mul h)⟩) r u h).2
  rw [integral_eq_intervalIntegral fun u hu => by rw [hG0 u hu, zero_mul],
    integral_eq_intervalIntegral fun u hu => by rw [hS0 u hu, zero_mul]]
  set E' : ℝ → ℂ := fun u => phaseExp r lam u * (((lam * (r * u⁻¹ - 2 * π) : ℝ) : ℂ) * I)
    with hE'_def
  have hr2 : r ^ 2 ≤ 3 := by nlinarith [abs_le.mp hr, sq_abs r]
  -- On `[1/2, 3]`, `G E = q E' / (iλ)`.
  have hpt : Set.EqOn (fun u => G (r, u) * phaseExp r lam u) (fun u => q u * E' u * (-I / lam))
      (Set.uIcc (1 / 2 : ℝ) 3) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hden : r - 2 * π * u ≠ 0 := by
      nlinarith [abs_le.mp hr, Real.two_le_pi, hu.1]
    have key : (invPhase (r, u) : ℂ) * ((lam * (r * u⁻¹ - 2 * π) : ℝ) : ℂ) = lam := by
      rw [← ofReal_mul]
      congr 1
      simp only [invPhase, cut_eq_one hr2, one_mul]
      rw [show r * u⁻¹ - 2 * π = (r - 2 * π * u) / u by field_simp]
      field_simp
      exact div_self fun h => hden (by linarith)
    have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam
    simp only [hq_def, hH_def, hE'_def]
    calc G (r, u) * phaseExp r lam u
        = G (r, u) * phaseExp r lam u * (lam * (I * -I) / lam) := by
          rw [show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], mul_one, div_self hlamC,
            mul_one]
      _ = G (r, u) * (invPhase (r, u) : ℂ) *
            (phaseExp r lam u * (((lam * (r * u⁻¹ - 2 * π) : ℝ) : ℂ) * I)) * (-I / lam) := by
          rw [← key]
          ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_mul_const]
  have hcont : ContinuousOn E' (Set.uIcc (1 / 2 : ℝ) 3) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    refine ContinuousAt.continuousWithinAt ?_
    refine ((hasDerivAt_phaseExp r lam hu0).continuousAt).mul
      ((continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
    exact continuousAt_const.mul ((continuousAt_const.mul (continuousAt_inv₀ hu0.ne')).sub
      continuousAt_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1 / 2) (b := 3)
    (u := q) (v := phaseExp r lam) (u' := fun u => ibpStep G (r, u)) (v' := E')
    (fun u _ => hq' u)
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact hasDerivAt_phaseExp r lam (by linarith [hu.1]))
    ((contDiff_pderiv hH).continuous.comp (continuous_const.prodMk continuous_id)
      |>.intervalIntegrable _ _)
    (hcont.intervalIntegrable)
  have hq3 : q 3 = 0 := by
    simp only [hq_def, hH_def]
    rw [hG0 3 (by norm_num), zero_mul]
  have hq12 : q (1 / 2) = 0 := by
    simp only [hq_def, hH_def]
    rw [hG0 (1 / 2) (by norm_num), zero_mul]
  rw [hibp, hq3, hq12]
  ring

-- Iterated integration by parts.
private theorem integral_mul_phaseExp_eq_iterate {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hsupp : ∀ r u, G (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2) {r : ℝ}
    (hr : |r| ≤ 1) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    ∫ u, G (r, u) * phaseExp r lam u =
      (I / lam) ^ k * ∫ u, (ibpStep^[k] G) (r, u) * phaseExp r lam u := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hk, hks⟩ := ibpStep_iterate_spec hG hsupp k
    rw [ih, integral_mul_phaseExp_eq hk (fun r u h => (hks r u h).2) hr hlam,
      Function.iterate_succ_apply', pow_succ]
    ring

-- The first amplitude: `cut r · w(u)²`.
private noncomputable def amp₀ (p : ℝ × ℝ) : ℂ := ((cut p.1 * weight p.2 ^ 2 : ℝ) : ℂ)

private theorem contDiff_amp₀ : ContDiff ℝ ∞ amp₀ :=
  ofRealCLM.contDiff.comp ((contDiff_cut.comp contDiff_fst).mul
    ((contDiff_weight.comp contDiff_snd).pow 2))

private theorem amp₀_ne_zero :
    ∀ r u, amp₀ (r, u) ≠ 0 → r ∈ Set.Icc (-2 : ℝ) 2 ∧ u ∈ Set.Icc (1 : ℝ) 2 := by
  intro r u h
  simp only [amp₀, ne_eq, ofReal_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    not_or] at h
  obtain ⟨hc, hw⟩ := h
  refine ⟨?_, ?_⟩
  · have : r ^ 2 < 4 := by
      by_contra h4
      exact hc (cut_eq_zero (not_lt.mp h4))
    constructor <;> nlinarith
  · by_contra hu
    exact hw (weight_eq_zero_of_notMem hu)

private theorem hFun_eq_mul_exp' (t u : ℝ) :
    hFun t u = ((weight u ^ 2 : ℝ) : ℂ) * cexp (((t * Real.log u : ℝ) : ℂ) * I) := by
  unfold hFun
  rcases le_or_gt u 0 with hu | hu
  · rw [weight_eq_zero_of_notMem fun h => by linarith [h.1]]
    simp
  · rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le]
    congr 2
    push_cast
    ring

-- `ĥ_t(ξ)` as an oscillatory integral with phase `ξ (r log u - 2πu)`, `r = t / ξ`.
private theorem fourier_hFun_eq_integral {t ξ : ℝ} (hξ : ξ ≠ 0) (hr : |t / ξ| ≤ 1) :
    𝓕 (hFun t) ξ = ∫ u, amp₀ (t / ξ, u) * phaseExp (t / ξ) ξ u := by
  rw [Real.fourier_real_eq]
  congr 1
  funext u
  have hr2 : (t / ξ) ^ 2 ≤ 3 := by nlinarith [abs_le.mp hr, sq_abs (t / ξ)]
  rw [hFun_eq_mul_exp', Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  simp only [amp₀, phaseExp, cut_eq_one hr2, one_mul]
  push_cast
  have e : cexp (2 * π * -(u * ξ) * I) * cexp (t * Real.log u * I) =
      cexp (ξ * (t / ξ * Real.log u - 2 * π * u) * I) := by
    rw [← Complex.exp_add]
    congr 1
    have hξC : (ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hξ
    field_simp
    ring
  linear_combination ((weight u : ℂ) ^ 2) * e

/-- **Uniform non-stationary phase for $\hat h_t$.** For every $j \ge 0$ there is $C$ such that
for all real $t$ and $\xi$ with $|t| \le |\xi|$, $|\hat h_t(\xi)|\, |\xi|^j \le C$: the phase
$t \log u - 2\pi \xi u$ of $\hat h_t(\xi)$ has derivative of size $\asymp |\xi|$ on the support
$[1, 2]$ of $h_t$. -/
public theorem exists_bound_fourier_hFun_of_abs_le (j : ℕ) :
    ∃ C : ℝ, ∀ t ξ : ℝ, |t| ≤ |ξ| → ‖𝓕 (hFun t) ξ‖ * |ξ| ^ j ≤ C := by
  obtain ⟨hk, hks⟩ := ibpStep_iterate_spec contDiff_amp₀ amp₀_ne_zero j
  obtain ⟨B, hB⟩ := exists_bound_of_support hk.continuous isCompact_Icc hks
  refine ⟨max B 1, fun t ξ htξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rcases j with _ | j
    · rw [pow_zero, mul_one]
      exact (norm_fourier_hFun_le _ _).trans (le_max_right _ _)
    · rw [abs_zero, zero_pow (Nat.succ_ne_zero j), mul_zero]
      exact (zero_le_one).trans (le_max_right _ _)
  · have hr : |t / ξ| ≤ 1 := by
      rw [abs_div]
      exact div_le_one_of_le₀ htξ (abs_nonneg _)
    rw [fourier_hFun_eq_integral hξ hr,
      integral_mul_phaseExp_eq_iterate contDiff_amp₀ amp₀_ne_zero hr hξ j]
    have hint : ‖∫ u, (ibpStep^[j] amp₀) (t / ξ, u) * phaseExp (t / ξ) ξ u‖ ≤ B := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (1 : ℝ) 2)
        fun u hu => by
          have : (ibpStep^[j] amp₀) (t / ξ, u) = 0 := by
            by_contra h
            exact hu (hks _ u h).2
          rw [this, zero_mul]]
      refine (norm_setIntegral_le_of_norm_le_const (C := B) (by simp [Real.volume_Icc])
        fun u _ => ?_).trans ?_
      · rw [norm_mul, norm_phaseExp, mul_one]
        exact hB _ u
      · rw [Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
    have hξ0 : 0 < |ξ| := abs_pos.mpr hξ
    rw [norm_mul, norm_pow, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs]
    calc (1 / |ξ|) ^ j * ‖∫ u, (ibpStep^[j] amp₀) (t / ξ, u) * phaseExp (t / ξ) ξ u‖ * |ξ| ^ j
        = ‖∫ u, (ibpStep^[j] amp₀) (t / ξ, u) * phaseExp (t / ξ) ξ u‖ *
            ((1 / |ξ|) ^ j * |ξ| ^ j) := by ring
      _ = ‖∫ u, (ibpStep^[j] amp₀) (t / ξ, u) * phaseExp (t / ξ) ξ u‖ := by
          rw [← mul_pow, one_div_mul_cancel hξ0.ne', one_pow, mul_one]
      _ ≤ max B 1 := hint.trans (le_max_left _ _)

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
