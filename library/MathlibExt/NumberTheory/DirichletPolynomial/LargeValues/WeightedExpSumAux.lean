/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integration by parts in oscillatory integrals

For a real phase $\varphi$ and a real amplitude $a$ vanishing at the end points of an interval
$[\alpha, \beta]$ on which $\varphi'$ does not vanish, writing
$e^{i\varphi} = (i \varphi')^{-1} (e^{i\varphi})'$ and integrating by parts gives
$$\int_\alpha^\beta a\, e^{i\varphi} = i \int_\alpha^\beta (a/\varphi')'\, e^{i\varphi}.$$
This file proves the identity in a form with an arbitrary function $\psi$ satisfying
$\varphi' \psi = 1$, and two consequences:

* **two integrations by parts**: if $|\varphi'| \ge L$, $|\varphi''| \le L$ and
  $|\varphi'''| \le L$, and the amplitude and its first two derivatives are bounded by $M$ and the
  amplitude and its derivative vanish at the end points, then the integral is at most
  $8 (\beta - \alpha) M / L^2$;
* **decay in the parameter** for the phase $\tau \log x$: for a smooth amplitude vanishing
  outside $[1, 2]$ and every $j \ge 0$, $\int_{1/2}^{3} a(x)\, x^{i\tau}\, dx = O_j(|\tau|^{-j})$.

These are the non-stationary phase estimates used for the smoothly weighted exponential sum
$\sum_n w(n/X) n^{i\tau}$ in the proof given here of the Montgomery–Halász–Huxley estimate, as
used by [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(§1, (1.1))][guth2024largevalues].

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory Set Filter Topology
open scoped ContDiff

/-- **Integration by parts in an oscillatory integral.** Let $\alpha \le \beta$, let $a$, $\psi$
and $\varphi$ be real functions differentiable on $[\alpha, \beta]$ with continuous derivatives
$a'$, $\psi'$, $\varphi'$ there, such that $\varphi' \psi = 1$ on $[\alpha, \beta]$ and
$a(\alpha) = a(\beta) = 0$. Then
$$\int_\alpha^\beta a(x)\, e^{i\varphi(x)}\, dx
= i \int_\alpha^\beta \bigl(a'(x) \psi(x) + a(x) \psi'(x)\bigr)\, e^{i\varphi(x)}\, dx.$$ -/
public theorem integral_mul_exp_eq_integral_deriv {α β : ℝ} (hαβ : α ≤ β)
    {a a₁ ψ ψ₁ φ φ₁ : ℝ → ℝ}
    (ha : ∀ x ∈ Icc α β, HasDerivAt a (a₁ x) x) (ha₁ : ContinuousOn a₁ (Icc α β))
    (hψ : ∀ x ∈ Icc α β, HasDerivAt ψ (ψ₁ x) x) (hψ₁ : ContinuousOn ψ₁ (Icc α β))
    (hφ : ∀ x ∈ Icc α β, HasDerivAt φ (φ₁ x) x) (hφ₁ : ContinuousOn φ₁ (Icc α β))
    (hφψ : ∀ x ∈ Icc α β, φ₁ x * ψ x = 1) (haα : a α = 0) (haβ : a β = 0) :
    ∫ x in α..β, (a x : ℂ) * cexp (φ x * I) =
      I * ∫ x in α..β, ((a₁ x * ψ x + a x * ψ₁ x : ℝ) : ℂ) * cexp (φ x * I) := by
  have hca : ContinuousOn a (Icc α β) := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have hcψ : ContinuousOn ψ (Icc α β) := fun x hx => (hψ x hx).continuousAt.continuousWithinAt
  have hcφ : ContinuousOn φ (Icc α β) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hu : ∀ x ∈ uIcc α β, HasDerivAt (fun x => ((a x * ψ x : ℝ) : ℂ))
      ((a₁ x * ψ x + a x * ψ₁ x : ℝ) : ℂ) x := by
    intro x hx
    rw [uIcc_of_le hαβ] at hx
    exact ((ha x hx).mul (hψ x hx)).ofReal_comp
  have hv : ∀ x ∈ uIcc α β, HasDerivAt (fun x => cexp (φ x * I))
      (cexp (φ x * I) * (φ₁ x * I)) x := by
    intro x hx
    rw [uIcc_of_le hαβ] at hx
    exact ((hφ x hx).ofReal_comp.mul_const I).cexp
  have hu' : IntervalIntegrable (fun x => ((a₁ x * ψ x + a x * ψ₁ x : ℝ) : ℂ)) volume α β :=
    ContinuousOn.intervalIntegrable_of_Icc hαβ
      (continuous_ofReal.comp_continuousOn ((ha₁.mul hcψ).add (hca.mul hψ₁)))
  have hce : ContinuousOn (fun x => cexp (φ x * I)) (Icc α β) :=
    continuous_exp.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn hcφ).mul continuousOn_const)
  have hv' : IntervalIntegrable (fun x => cexp (φ x * I) * (φ₁ x * I)) volume α β :=
    ContinuousOn.intervalIntegrable_of_Icc hαβ
      (hce.mul ((continuous_ofReal.comp_continuousOn hφ₁).mul continuousOn_const))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [haα, haβ, zero_mul, ofReal_zero, sub_zero] at h
  have hl : ∫ x in α..β, ((a x * ψ x : ℝ) : ℂ) * (cexp (φ x * I) * (φ₁ x * I)) =
      I * ∫ x in α..β, (a x : ℂ) * cexp (φ x * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hαβ] at hx
    have h1 : ((φ₁ x : ℂ) * (ψ x : ℂ)) = 1 := by exact_mod_cast hφψ x hx
    push_cast
    linear_combination (I * (a x : ℂ) * cexp (φ x * I)) * h1
  rw [hl] at h
  linear_combination (-I) * h + (∫ x in α..β, (a x : ℂ) * cexp (φ x * I)) * I_sq

-- The three bounds on `1 / φ'` and its derivatives used by two integrations by parts.
private theorem abs_inv_le {L p : ℝ} (hL : 0 < L) (hp : L ≤ |p|) : |p⁻¹| ≤ L⁻¹ := by
  rw [abs_inv]
  exact inv_anti₀ hL hp

private theorem abs_div_sq_le {L p q : ℝ} (hL : 0 < L) (hp : L ≤ |p|) (hq : |q| ≤ L) :
    |-q / p ^ 2| ≤ L⁻¹ := by
  rw [abs_div, abs_neg, abs_pow]
  calc |q| / |p| ^ 2 ≤ L / L ^ 2 :=
        div_le_div₀ hL.le hq (by positivity) (pow_le_pow_left₀ hL.le hp 2)
    _ = L⁻¹ := by field_simp

private theorem abs_second_le {L p q r : ℝ} (hL : 0 < L) (hp : L ≤ |p|) (hq : |q| ≤ L)
    (hr : |r| ≤ L) : |-r / p ^ 2 + 2 * q ^ 2 / p ^ 3| ≤ 3 * L⁻¹ := by
  have h1 : |-r / p ^ 2| ≤ L⁻¹ := abs_div_sq_le hL hp hr
  have h2 : |2 * q ^ 2 / p ^ 3| ≤ 2 * L⁻¹ := by
    rw [abs_div, abs_mul, abs_pow, abs_pow, abs_two]
    calc 2 * |q| ^ 2 / |p| ^ 3 ≤ 2 * L ^ 2 / L ^ 3 := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hL.le hp 3)
          gcongr
      _ = 2 * L⁻¹ := by field_simp
  calc _ ≤ |-r / p ^ 2| + |2 * q ^ 2 / p ^ 3| := abs_add_le _ _
    _ ≤ L⁻¹ + 2 * L⁻¹ := add_le_add h1 h2
    _ = 3 * L⁻¹ := by ring

/-- **Two integrations by parts.** Let $\alpha \le \beta$, $L > 0$ and $M$ real. Let $g$ be a real
function, twice differentiable on $[\alpha, \beta]$ with continuous second derivative, with
$g(\alpha) = g(\beta) = g'(\alpha) = g'(\beta) = 0$ and $|g|, |g'|, |g''| \le M$ on
$[\alpha, \beta]$, and let $\varphi$ be a real function, three times differentiable on
$[\alpha, \beta]$ with continuous third derivative, with $|\varphi'| \ge L$, $|\varphi''| \le L$
and $|\varphi'''| \le L$ there. Then
$$\Bigl|\int_\alpha^\beta g(x)\, e^{i\varphi(x)}\, dx\Bigr| \le (\beta - \alpha)\,
\frac{8M}{L^2}.$$ -/
public theorem norm_integral_mul_exp_le_of_two_ibp {α β L M : ℝ} (hαβ : α ≤ β) (hL : 0 < L)
    {g g₁ g₂ φ φ₁ φ₂ φ₃ : ℝ → ℝ}
    (hg : ∀ x ∈ Icc α β, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x ∈ Icc α β, HasDerivAt g₁ (g₂ x) x)
    (hg₂ : ContinuousOn g₂ (Icc α β))
    (hφ : ∀ x ∈ Icc α β, HasDerivAt φ (φ₁ x) x) (hφ₁ : ∀ x ∈ Icc α β, HasDerivAt φ₁ (φ₂ x) x)
    (hφ₂ : ∀ x ∈ Icc α β, HasDerivAt φ₂ (φ₃ x) x) (hφ₃ : ContinuousOn φ₃ (Icc α β))
    (hgα : g α = 0) (hgβ : g β = 0) (hg₁α : g₁ α = 0) (hg₁β : g₁ β = 0)
    (hM : ∀ x ∈ Icc α β, |g x| ≤ M ∧ |g₁ x| ≤ M ∧ |g₂ x| ≤ M)
    (hlow : ∀ x ∈ Icc α β, L ≤ |φ₁ x|) (hφ₂b : ∀ x ∈ Icc α β, |φ₂ x| ≤ L)
    (hφ₃b : ∀ x ∈ Icc α β, |φ₃ x| ≤ L) :
    ‖∫ x in α..β, (g x : ℂ) * cexp (φ x * I)‖ ≤ (β - α) * (8 * M / L ^ 2) := by
  have hne : ∀ x ∈ Icc α β, φ₁ x ≠ 0 := fun x hx h => by
    have := hlow x hx
    rw [h, abs_zero] at this
    linarith
  have cont {f f' : ℝ → ℝ} (hf : ∀ x ∈ Icc α β, HasDerivAt f (f' x) x) :
      ContinuousOn f (Icc α β) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  set ψ : ℝ → ℝ := fun x => (φ₁ x)⁻¹ with hψdef
  set ψ₁ : ℝ → ℝ := fun x => -φ₂ x / φ₁ x ^ 2 with hψ₁def
  set ψ₂ : ℝ → ℝ := fun x => -φ₃ x / φ₁ x ^ 2 + 2 * φ₂ x ^ 2 / φ₁ x ^ 3 with hψ₂def
  have hψ : ∀ x ∈ Icc α β, HasDerivAt ψ (ψ₁ x) x := fun x hx =>
    (hφ₁ x hx).inv (hne x hx)
  have hψ₁ : ∀ x ∈ Icc α β, HasDerivAt ψ₁ (ψ₂ x) x := by
    intro x hx
    have h := (hφ₂ x hx).neg.div ((hφ₁ x hx).pow 2) (pow_ne_zero 2 (hne x hx))
    convert h using 1
    have := hne x hx
    simp only [ψ₂, Pi.pow_apply, Pi.neg_apply]
    field_simp
    ring
  have hcψ : ContinuousOn ψ (Icc α β) := cont hψ
  have hcψ₁ : ContinuousOn ψ₁ (Icc α β) := cont hψ₁
  have hcψ₂ : ContinuousOn ψ₂ (Icc α β) :=
    ((hφ₃.neg.div ((cont hφ₁).pow 2) fun x hx => pow_ne_zero 2 (hne x hx))).add
      ((continuousOn_const.mul ((cont hφ₂).pow 2)).div ((cont hφ₁).pow 3)
        fun x hx => pow_ne_zero 3 (hne x hx))
  have hφψ : ∀ x ∈ Icc α β, φ₁ x * ψ x = 1 := fun x hx => mul_inv_cancel₀ (hne x hx)
  set b : ℝ → ℝ := fun x => g₁ x * ψ x + g x * ψ₁ x with hbdef
  set b₁ : ℝ → ℝ := fun x => g₂ x * ψ x + g₁ x * ψ₁ x + (g₁ x * ψ₁ x + g x * ψ₂ x) with hb₁def
  have hb : ∀ x ∈ Icc α β, HasDerivAt b (b₁ x) x := fun x hx =>
    ((hg₁ x hx).mul (hψ x hx)).add ((hg x hx).mul (hψ₁ x hx))
  have hcb₁ : ContinuousOn b₁ (Icc α β) :=
    ((hg₂.mul hcψ).add ((cont hg₁).mul hcψ₁)).add (((cont hg₁).mul hcψ₁).add ((cont hg).mul hcψ₂))
  have h1 := integral_mul_exp_eq_integral_deriv hαβ hg (cont hg₁) hψ hcψ₁ hφ (cont hφ₁) hφψ hgα hgβ
  have h2 := integral_mul_exp_eq_integral_deriv hαβ hb hcb₁ hψ hcψ₁ hφ (cont hφ₁) hφψ
    (by simp [b, hgα, hg₁α]) (by simp [b, hgβ, hg₁β])
  have h12 : ∫ x in α..β, (g x : ℂ) * cexp (φ x * I) =
      I * (I * ∫ x in α..β, ((b₁ x * ψ x + b x * ψ₁ x : ℝ) : ℂ) * cexp (φ x * I)) := by
    rw [h1, ← h2]
  have hpt : ∀ x ∈ Icc α β, |b₁ x * ψ x + b x * ψ₁ x| ≤ 8 * M / L ^ 2 := by
    intro x hx
    obtain ⟨hM0, hM1, hM2⟩ := hM x hx
    have hM0' : 0 ≤ M := (abs_nonneg _).trans hM0
    have e0 : |ψ x| ≤ L⁻¹ := abs_inv_le hL (hlow x hx)
    have e1 : |ψ₁ x| ≤ L⁻¹ := abs_div_sq_le hL (hlow x hx) (hφ₂b x hx)
    have e2 : |ψ₂ x| ≤ 3 * L⁻¹ := abs_second_le hL (hlow x hx) (hφ₂b x hx) (hφ₃b x hx)
    have hLi : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
    have hbx : |b x| ≤ 2 * M * L⁻¹ := by
      calc |b x| ≤ |g₁ x| * |ψ x| + |g x| * |ψ₁ x| := by
            simp only [b, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ M * L⁻¹ + M * L⁻¹ := by gcongr
        _ = 2 * M * L⁻¹ := by ring
    have hb₁x : |b₁ x| ≤ 6 * M * L⁻¹ := by
      calc |b₁ x| ≤ |g₂ x| * |ψ x| + |g₁ x| * |ψ₁ x| + (|g₁ x| * |ψ₁ x| + |g x| * |ψ₂ x|) := by
            simp only [b₁]
            simp only [← abs_mul]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
        _ ≤ M * L⁻¹ + M * L⁻¹ + (M * L⁻¹ + M * (3 * L⁻¹)) := by gcongr
        _ = 6 * M * L⁻¹ := by ring
    calc |b₁ x * ψ x + b x * ψ₁ x| ≤ |b₁ x| * |ψ x| + |b x| * |ψ₁ x| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 6 * M * L⁻¹ * L⁻¹ + 2 * M * L⁻¹ * L⁻¹ := by gcongr
      _ = 8 * M / L ^ 2 := by field_simp; ring
  rw [h12, norm_mul, norm_mul, norm_I, one_mul, one_mul]
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := β)
    (C := 8 * M / L ^ 2)
    (f := fun x => ((b₁ x * ψ x + b x * ψ₁ x : ℝ) : ℂ) * cexp (φ x * I)) (fun x hx => by
      rw [uIoc_of_le hαβ] at hx
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      exact hpt x (Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hαβ), mul_comm] at hb'
  exact hb'

/-- **Vanishing of the derivative off a closed interval.** If $f$ vanishes outside $[a, b]$, then
so does its derivative. -/
public theorem deriv_eq_zero_of_forall_notMem {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∉ Icc a b, f x = 0) {x : ℝ} (hx : x ∉ Icc a b) : deriv f x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ => 0 :=
    eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy => hf y hy
  rw [h.deriv_eq, deriv_const]

/-- **Decay in the parameter of $\int a(x)\, x^{i\tau}\, dx$.** Let $a$ be a smooth real function
vanishing outside $[1, 2]$. For every $j \ge 0$ there is $C$ such that for every real
$\tau \ne 0$,
$$\Bigl|\int_{1/2}^{3} a(x)\, e^{i\tau \log x}\, dx\Bigr|\, |\tau|^j \le C.$$
Each integration by parts against $e^{i\tau \log x}$ gains a factor $\tau^{-1}$ and replaces $a$
by the function $x \mapsto x a'(x) + a(x)$, which is again smooth and vanishes outside $[1, 2]$. -/
public theorem exists_norm_integral_mul_exp_log_le (j : ℕ) :
    ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → (∀ x ∉ Icc (1 : ℝ) 2, a x = 0) →
      ∃ C : ℝ, ∀ τ : ℝ, τ ≠ 0 →
        ‖∫ x in (1 / 2 : ℝ)..3, (a x : ℂ) * cexp ((τ * Real.log x : ℝ) * I)‖ * |τ| ^ j ≤ C := by
  induction j with
  | zero =>
    intro a ha ha0
    obtain ⟨C, hC⟩ := ha.continuous.bounded_above_of_compact_support
      (HasCompactSupport.intro isCompact_Icc ha0)
    refine ⟨C * |3 - 1 / 2|, fun τ _ => ?_⟩
    rw [pow_zero, mul_one]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
    exact hC x
  | succ j ih =>
    intro a ha ha0
    have hda : ContDiff ℝ ∞ (deriv a) := by simpa using ha.iterate_deriv 1
    set a' : ℝ → ℝ := fun x => x * deriv a x + a x with ha'def
    have ha' : ContDiff ℝ ∞ a' := (contDiff_id.mul hda).add ha
    have ha'0 : ∀ x ∉ Icc (1 : ℝ) 2, a' x = 0 := fun x hx => by
      simp [a', ha0 x hx, deriv_eq_zero_of_forall_notMem ha0 hx]
    obtain ⟨C, hC⟩ := ih a' ha' ha'0
    refine ⟨C, fun τ hτ => ?_⟩
    have hpos : ∀ x ∈ Icc (1 / 2 : ℝ) 3, x ≠ 0 := fun x hx => by
      have := hx.1
      positivity
    have hcda : ContinuousOn (deriv a) (Icc (1 / 2 : ℝ) 3) := hda.continuous.continuousOn
    have h := integral_mul_exp_eq_integral_deriv (α := 1 / 2) (β := 3) (by norm_num)
      (a := a) (a₁ := deriv a) (ψ := fun x => x / τ) (ψ₁ := fun _ => 1 / τ)
      (φ := fun x => τ * Real.log x) (φ₁ := fun x => τ * x⁻¹)
      (fun x _ => (ha.differentiable (by simp) x).hasDerivAt) hcda
      (fun x _ => by simpa using (hasDerivAt_id x).div_const τ) continuousOn_const
      (fun x hx => (Real.hasDerivAt_log (hpos x hx)).const_mul τ)
      (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => hpos x hx))
      (fun x hx => by field_simp [hpos x hx])
      (ha0 _ (by norm_num)) (ha0 _ (by norm_num))
    have h' : ∫ x in (1 / 2 : ℝ)..3, (a x : ℂ) * cexp ((τ * Real.log x : ℝ) * I) =
        (I / τ) * ∫ x in (1 / 2 : ℝ)..3, (a' x : ℂ) * cexp ((τ * Real.log x : ℝ) * I) := by
      rw [h, show I / (τ : ℂ) = I * (τ : ℂ)⁻¹ from div_eq_mul_inv _ _, mul_assoc,
        ← intervalIntegral.integral_const_mul (τ : ℂ)⁻¹]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [a']
      push_cast
      field_simp
    rw [h', norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs, pow_succ]
    have hτ0 : |τ| ≠ 0 := (abs_pos.mpr hτ).ne'
    set N := ‖∫ x in (1 / 2 : ℝ)..3, (a' x : ℂ) * cexp ((τ * Real.log x : ℝ) * I)‖
    calc 1 / |τ| * N * (|τ| ^ j * |τ|) = N * |τ| ^ j * (|τ|⁻¹ * |τ|) := by ring
      _ = N * |τ| ^ j := by rw [inv_mul_cancel₀ hτ0, mul_one]
      _ ≤ C := hC τ hτ

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
