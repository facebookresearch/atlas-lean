/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import MathlibExt.Analysis.SpecialFunctions.ExponentialIntegral.E1.EulerConstantNormalization

/-!
# Theis drawdown in a confined aquifer

The similarity variable turns the radial equation into a first-order equation for the
flux. The prescribed well flux and decay at infinity determine the two integration constants.
The series and logarithmic approximation use the normalization of the principal exponential
integral on the positive real axis.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

noncomputable section

/-- Theis well function. $W(u) = \int_u^\infty e^{-y} / y\,dy$. -/
def wellFunction (u : ℝ) : ℝ :=
  ∫ y in Ioi u, Real.exp (-y) / y

/-- Theis similarity variable. $u = r^2 S / (4 T t)$. -/
def theisVariable (S T r t : ℝ) : ℝ :=
  r ^ 2 * S / (4 * T * t)

/-- Theis drawdown. $s(r, t) = Q\, W(r^2 S / (4 T t)) / (4 \pi T)$. -/
def theisDrawdown (Q S T r t : ℝ) : ℝ :=
  Q / (4 * Real.pi * T) * wellFunction (theisVariable S T r t)

-- The two generic partials use the first and second argument, respectively.
-- Here the arguments are (radius, time), not (time, axial coordinate).
/-- Radial derivative $\partial_r s(r, t)$. -/
abbrev radialDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  PhyslibExt.Electromagnetism.SeparableVacuumMaxwell.partialTime s r t

/-- Second radial derivative $\partial_r^2 s(r, t)$, taking the first partial twice. -/
abbrev radialDeriv2 (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  radialDeriv (radialDeriv s) r t

/-- Time derivative $\partial_t s(r, t)$. -/
abbrev timeDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  PhyslibExt.Electromagnetism.SeparableVacuumMaxwell.partialZ s r t

/-- Radial confined-aquifer equation.
$S \partial_t s = T (\partial_r^2 s + \frac{1}{r} \partial_r s)$ at every $r > 0$, $t > 0$. -/
def IsRadialAquiferSolution (S T : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → 0 < t →
    S * timeDeriv s r t = T * (radialDeriv2 s r t + (1 / r) * radialDeriv s r t)

/-! ## The well function on the positive real axis -/

variable {u S T r t Q : ℝ}

-- Translate the tail by its lower endpoint to match the kernel normalized at infinity.
private lemma wellFunction_ofReal (hu : 0 < u) :
    (wellFunction u : ℂ) = Complex.ein u - (Real.log u : ℂ) - Real.eulerMascheroniConstant := by
  have h := Complex.euler_constant_normalization u hu
  rw [Complex.principalExponentialIntegralE1_eq_raw, Complex.principalExponentialIntegralE1Raw,
    ← Complex.ofReal_log hu.le, ← integral_const_mul] at h
  have hp : (fun t : ℝ => t + u) ⁻¹' Ioi u = Ioi 0 := by
    ext t
    simp
  rw [h, wellFunction, ← integral_complex_ofReal,
    ← (measurePreserving_add_right volume u).setIntegral_preimage_emb
      (MeasurableEquiv.addRight u).measurableEmbedding, hp]
  apply integral_congr_ae
  filter_upwards with t
  rw [show -(t + u) = -u + -t by ring, Real.exp_add, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    mul_div_assoc]

private lemma wellFunction_deriv (hu : 0 < u) :
    HasDerivAt wellFunction (-Real.exp (-u) / u) u := by
  have hm := congrArg Complex.re (Complex.mul_deriv_ein u)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hm
  have he := (Complex.differentiable_ein (u : ℂ)).hasDerivAt.real_of_complex
  refine (((he.sub (Real.hasDerivAt_log hu.ne')).sub_const Real.eulerMascheroniConstant).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · apply (mul_right_inj' hu.ne').mp
    rw [mul_sub, hm, mul_inv_cancel₀ hu.ne', mul_div_cancel₀ _ hu.ne']
    ring
  · filter_upwards [lt_mem_nhds hu] with x hx
    simpa only [Complex.ofReal_re, Complex.sub_re, Pi.sub_apply] using
      congrArg Complex.re (wellFunction_ofReal hx)

private lemma wellFunction_smooth : ContDiffOn ℝ ∞ wellFunction (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (wellFunction_deriv hx).differentiableAt.differentiableWithinAt, ?_⟩
  apply ContDiffOn.congr (f := fun x : ℝ => -Real.exp (-x) / x)
  · exact contDiffOn_id.neg.exp.neg.div contDiffOn_id fun x hx => (mem_Ioi.mp hx).ne'
  · exact fun x hx => (wellFunction_deriv hx).deriv

private lemma wellFunction_decay : Tendsto wellFunction atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun x : ℝ => Real.exp (-x) / x) tendsto_id

private lemma wellFunction_series (hu : 0 < u) :
    HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
      (-Real.eulerMascheroniConstant - Real.log u - wellFunction u) := by
  have hs : Summable (fun k : ℕ => u ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial u)
  have ht : Summable (fun k : ℕ => Complex.einTerm k u) := by
    refine hs.of_norm_bounded fun k => ?_
    simp only [Complex.einTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, Complex.norm_natCast]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) ?_)
    exact_mod_cast (Nat.succ_pos k : 1 ≤ k + 1)
  apply Complex.hasSum_ofReal.mp
  rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_neg, wellFunction_ofReal hu,
    show -(Real.eulerMascheroniConstant : ℂ) - (Real.log u : ℂ) -
      (Complex.ein u - (Real.log u : ℂ) - Real.eulerMascheroniConstant) = -Complex.ein u by ring]
  refine ht.hasSum.neg.congr_fun fun k => ?_
  simp only [Complex.einTerm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one, neg_eq_neg_one_mul (u : ℂ), mul_pow, pow_succ]
  ring

private lemma wellFunction_error :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial 1)
  refine ⟨∑' k : ℕ, (1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ), fun u hu hu₁ => ?_⟩
  rw [abs_sub_comm, ← Real.norm_eq_abs]
  refine (wellFunction_series hu).norm_le_of_bounded (hs.hasSum.mul_right u) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hu, abs_of_pos (by positivity),
    one_pow, div_mul_eq_mul_div, one_mul]
  exact div_le_div₀ hu.le (pow_le_of_le_one hu.le hu₁ (by omega)) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by simp))

/-! ## Reduction to a first-order equation for the normalized flux -/

variable {A : ℝ} {F G : ℝ → ℝ}

private lemma variable_pos (hS : 0 < S) (hT : 0 < T) (hr : 0 < r) (ht : 0 < t) :
    0 < theisVariable S T r t := by
  unfold theisVariable
  positivity

private lemma variable_radial (S T r t : ℝ) :
    HasDerivAt (fun x => theisVariable S T x t) (2 * r * S / (4 * T * t)) r := by
  simpa [theisVariable] using (((hasDerivAt_id' r).pow 2).mul_const S).div_const (4 * T * t)

-- Write u F'(u) = A G(u). Then r ∂ᵣ F(u) = 2 A G(u).
private lemma profile_radial (hS : 0 < S) (hT : 0 < T)
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt F (A * G x / x) x) (hr : 0 < r) (ht : 0 < t) :
    radialDeriv (fun x y => F (theisVariable S T x y)) r t =
      2 * A * G (theisVariable S T r t) / r := by
  have hd := (hF _ (variable_pos hS hT hr ht)).comp r (variable_radial S T r t)
  refine hd.deriv.trans ?_
  unfold theisVariable
  field_simp

private lemma profile_time (hS : 0 < S) (hT : 0 < T)
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt F (A * G x / x) x) (hr : 0 < r) (ht : 0 < t) :
    S * timeDeriv (fun x y => F (theisVariable S T x y)) r t =
      S * A / t * (-G (theisVariable S T r t)) := by
  have hd := (hasDerivAt_const t (r ^ 2 * S)).fun_div
    ((hasDerivAt_id' t).const_mul (4 * T)) (by dsimp; positivity)
  have hc := (hF _ (variable_pos hS hT hr ht)).comp t hd
  refine congrArg (S * ·) hc.deriv |>.trans ?_
  unfold theisVariable
  field_simp
  ring

private lemma profile_laplacian (hS : 0 < S) (hT : 0 < T)
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt F (A * G x / x) x)
    (hG : DifferentiableOn ℝ G (Ioi 0)) (hr : 0 < r) (ht : 0 < t) :
    let s := fun x y => F (theisVariable S T x y)
    T * (radialDeriv2 s r t + 1 / r * radialDeriv s r t) =
      S * A / t * deriv G (theisVariable S T r t) := by
  have hd := (hG.differentiableAt (Ioi_mem_nhds (variable_pos hS hT hr ht))).hasDerivAt
  have hc := ((hd.comp r (variable_radial S T r t)).const_mul (2 * A)).fun_div
    (hasDerivAt_id' r) hr.ne'
  have he : (fun x => deriv (fun y => F (theisVariable S T y t)) x) =ᶠ[𝓝 r]
      fun x => 2 * A * G (theisVariable S T x t) / x := by
    filter_upwards [lt_mem_nhds hr] with x hx using profile_radial hS hT hF hx ht
  change T * (deriv (fun x => deriv (fun y => F (theisVariable S T y t)) x) r +
    1 / r * radialDeriv (fun x y => F (theisVariable S T x y)) r t) = _
  rw [(hc.congr_of_eventuallyEq he).deriv, profile_radial hS hT hF hr ht]
  simp only [Function.comp_apply]
  field_simp
  ring

-- Both sides have the same nonzero prefactor S A / t. Every positive u is attained at r = 1.
private lemma profile_equation_iff (hS : 0 < S) (hT : 0 < T) (hA : A ≠ 0)
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt F (A * G x / x) x)
    (hG : DifferentiableOn ℝ G (Ioi 0)) :
    IsRadialAquiferSolution S T (fun x y => F (theisVariable S T x y)) ↔
      ∀ x : ℝ, 0 < x → deriv G x = -G x := by
  constructor
  · intro hp x hx
    let y := S / (4 * T * x)
    have hy : 0 < y := by unfold y; positivity
    have he := hp 1 y one_pos hy
    rw [profile_time hS hT hF one_pos hy, profile_laplacian hS hT hF hG one_pos hy,
      show theisVariable S T 1 y = x by unfold theisVariable y; field_simp] at he
    exact mul_left_cancel₀ (by positivity : S * A / y ≠ 0) he.symm
  · intro hg x y hx hy
    rw [profile_time hS hT hF hx hy, profile_laplacian hS hT hF hG hx hy,
      hg _ (variable_pos hS hT hx hy)]

private lemma profile_flux_limit (hS : 0 < S) (hT : 0 < T)
    (hF : ∀ x : ℝ, 0 < x → HasDerivAt F (A * G x / x) x)
    {c : ℝ} (hc : ∀ x : ℝ, 0 < x → G x = c * Real.exp (-x)) (ht : 0 < t) :
    Tendsto (fun r => 2 * Real.pi * T * r *
      radialDeriv (fun x y => F (theisVariable S T x y)) r t)
      (𝓝[>] 0) (𝓝 (4 * Real.pi * T * A * c)) := by
  have hv : Tendsto (fun r => theisVariable S T r t) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [theisVariable] using ((hi.pow 2).mul_const S).div_const (4 * T * t)
  have hl := hv.neg.rexp.const_mul (4 * Real.pi * T * A * c)
  rw [neg_zero, Real.exp_zero, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [profile_radial hS hT hF hr' ht, hc _ (variable_pos hS hT hr' ht)]
  field_simp
  ring

-- The integrating factor exp(u) turns the normalized flux equation into a constant.
private lemma profile_flux_shape (hG : DifferentiableOn ℝ G (Ioi 0))
    (hode : ∀ x : ℝ, 0 < x → deriv G x = -G x) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x → G x = c * Real.exp (-x) := by
  have hz (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => G y * Real.exp y) 0 x := by
    have hd := (hG.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    refine (hd.mul (Real.hasDerivAt_exp x)).congr_deriv ?_
    rw [hode x hx]
    ring
  obtain ⟨c, hc⟩ := (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioi
    (f := fun y => G y * Real.exp y)
    (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt) (fun {_} hx => (hz _ hx).deriv)
  refine ⟨c, fun x hx => ?_⟩
  rw [← hc x hx, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma profile_unique (hS : 0 < S) (hT : 0 < T) (hQ : 0 < Q)
    (hF : ContDiffOn ℝ 2 F (Ioi 0)) (hlim : Tendsto F atTop (𝓝 0))
    (hp : IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)))
    (hflux : Tendsto (fun r => 2 * Real.pi * T * r *
      radialDeriv (fun x y => F (theisVariable S T x y)) r 1) (𝓝[>] 0) (𝓝 (-Q)))
    (hu : 0 < u) : F u = Q / (4 * Real.pi * T) * wellFunction u := by
  let B := Q / (4 * Real.pi * T)
  have hB : 0 < B := by unfold B; positivity
  let G := fun x => x * deriv F x / (-B)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (-B * G x / x) x := by
    refine ((hF.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx)).hasDerivAt.congr_deriv ?_
    unfold G
    field_simp
  have hd' : ContDiffOn ℝ 1 (deriv F) (Ioi 0) := hF.deriv_of_isOpen isOpen_Ioi le_rfl
  have hG : DifferentiableOn ℝ G (Ioi 0) :=
    (differentiableOn_id.mul (hd'.differentiableOn one_ne_zero)).div_const (-B)
  obtain ⟨c, hc⟩ := profile_flux_shape hG
    ((profile_equation_iff hS hT (neg_ne_zero.mpr hB.ne') hd hG).mp hp)
  have hc₁ : c = 1 := by
    have he := tendsto_nhds_unique (profile_flux_limit hS hT hd hc one_pos) hflux
    rw [show 4 * Real.pi * T * -B = -Q by unfold B; field_simp] at he
    exact mul_left_cancel₀ (neg_ne_zero.mpr hQ.ne') (he.trans (mul_one _).symm)
  -- Decay at infinity fixes the additive constant, independently of the flux condition.
  have hz (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y => F y - B * wellFunction y) 0 x := by
    refine ((hd x hx).sub ((wellFunction_deriv hx).const_mul B)).congr_deriv ?_
    rw [hc x hx, hc₁]
    ring
  obtain ⟨a, ha⟩ := (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero
    isPreconnected_Ioi
    (f := fun y => F y - B * wellFunction y)
    (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt) (fun {_} hx => (hz _ hx).deriv)
  have ha₀ : a = 0 := by
    have hl := hlim.sub (wellFunction_decay.const_mul B)
    rw [mul_zero, sub_zero] at hl
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl
      ((eventually_gt_atTop 0).mono fun x hx => (ha x hx).symm)
  exact sub_eq_zero.mp ((ha u hu).trans ha₀)

private lemma drawdown_smooth (hS : 0 < S) (hT : 0 < T) (Q : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => theisDrawdown Q S T p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => theisVariable S T p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
    refine ((contDiffOn_fst.pow 2).mul contDiffOn_const).div
      (contDiffOn_const.mul contDiffOn_snd) ?_
    exact fun p hp => mul_ne_zero (by positivity) (mem_Ioi.mp hp.2).ne'
  exact contDiffOn_const.mul (wellFunction_smooth.comp hv fun p hp =>
    variable_pos hS hT hp.1 hp.2)

/-- **Theis's nonequilibrium confined-aquifer similarity solution.**
Let $T, S, Q > 0$. Let $W(u) = \int_u^\infty e^{-y}/y\,dy$, $u(r, t) = r^2 S/(4Tt)$ and
$s(r, t) = \frac{Q}{4\pi T} W(u(r, t))$. Say that a function $\tilde s(r, t)$ solves the radial
equation if $S\,\partial_t \tilde s = T(\partial_r^2 \tilde s + \frac{1}{r}\partial_r \tilde s)$ at
every $r > 0$ and $t > 0$. Then:
1. $s$ is $C^k$ on $\{(r, t) : r > 0,\ t > 0\}$ for every $k \in \mathbb{N}$ and solves the radial
   equation; $s(r, t) \to 0$ as $t \to 0^+$ for every $r > 0$; $s(r, t) \to 0$ as $r \to \infty$ for
   every $t > 0$; and $2\pi T r\,\partial_r s(r, t) \to -Q$ as $r \to 0^+$ for every $t > 0$.
   Moreover, if $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $(0, \infty)$, $F(v) \to 0$ as
   $v \to \infty$, $(r, t) \mapsto F(u(r, t))$ solves the radial equation, and
   $2\pi T r\,\partial_r F(u(r, t)) \to -Q$ as $r \to 0^+$ for every $t > 0$, then
   $F(v) = \frac{Q}{4\pi T} W(v)$ for every $v > 0$.
2. For every $u > 0$ the series $\sum_{k \ge 1} (-u)^k/(k\,k!)$ converges to
   $-\gamma - \ln u - W(u)$, where $\gamma$ is the Euler–Mascheroni constant. There is a constant
   $C$ such that $|W(u) - (-\gamma - \ln u)| \le C u$ for every $0 < u \le 1$.

Sources:
- C. V. Theis, The relation between the lowering of the piezometric surface and the rate and
  duration of discharge of a well using ground-water storage, *Transactions, American Geophysical
  Union* 16 (1935), no. 2, pp. 519-524,
  [DOI:10.1029/tr016i002p00519](https://doi.org/10.1029/tr016i002p00519), at the derivation of the
  drawdown formula with the exponential-integral well function $W(u)$ and the series for $W(u)$, for
  item 1 and the series in item 2 (not read; unverified).
- H. H. Cooper and C. E. Jacob, A generalized graphical method for evaluating formation constants
  and summarizing well-field history, *Transactions, American Geophysical Union* 27 (1946), no.
  4, pp. 526-534, [DOI:10.1029/tr027i004p00526](https://doi.org/10.1029/tr027i004p00526), at the
  truncation of the series for $W(u)$ to its logarithmic terms for small $u$, for the last
  sentence of item 2 (not read; unverified). -/
theorem theis_confined_aquifer_similarity_solution
    (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hQ : 0 < Q) :
    let s := theisDrawdown Q S T
    ((∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℝ => s p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ∧
      IsRadialAquiferSolution S T s ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun t => s r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun r => s r t) atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r * radialDeriv s r t) (𝓝[>] 0) (𝓝 (-Q)))) ∧
    (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) → Tendsto F atTop (𝓝 0) →
      IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r *
            radialDeriv (fun r' t' => F (theisVariable S T r' t')) r t)
          (𝓝[>] 0) (𝓝 (-Q))) →
      ∀ u : ℝ, 0 < u → F u = Q / (4 * Real.pi * T) * wellFunction u) ∧
    (∀ u : ℝ, 0 < u →
      HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
        (-Real.eulerMascheroniConstant - Real.log u - wellFunction u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u) := by
  let B := Q / (4 * Real.pi * T)
  have hB : 0 < B := by unfold B; positivity
  let G := fun x : ℝ => Real.exp (-x)
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun v => B * wellFunction v) (-B * G x / x) x := by
    refine ((wellFunction_deriv hx).const_mul B).congr_deriv ?_
    unfold G
    ring
  have hg (x : ℝ) : HasDerivAt G (-G x) x := by
    simpa [G] using (hasDerivAt_id' x).neg.exp
  have hlim : Tendsto (fun v => B * wellFunction v) atTop (𝓝 0) := by
    simpa using wellFunction_decay.const_mul B
  refine ⟨⟨contDiffOn_infty.mp (drawdown_smooth hS hT Q), ?_, ?_, ?_, ?_⟩, ?_,
    fun _ hu => wellFunction_series hu, wellFunction_error⟩
  · have hG : DifferentiableOn ℝ G (Ioi 0) :=
      fun x _ => (hg x).differentiableAt.differentiableWithinAt
    exact (profile_equation_iff hS hT (neg_ne_zero.mpr hB.ne') hd hG).mpr fun x _ => (hg x).deriv
  · intro r hr
    have hv : Tendsto (fun t => theisVariable S T r t) (𝓝[>] 0) atTop := by
      have ha : 0 < r ^ 2 * S / (4 * T) := by positivity
      simp_rw [theisVariable, div_mul_eq_div_div (r ^ 2 * S) (4 * T)]
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    exact hlim.comp hv
  · intro t ht
    have hv : Tendsto (fun r => theisVariable S T r t) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hS).atTop_div_const (by positivity)
    exact hlim.comp hv
  · intro t ht
    have hf := profile_flux_limit hS hT hd (c := 1) (fun x _ => (one_mul _).symm) ht
    rw [mul_one, show 4 * Real.pi * T * -B = -Q by unfold B; field_simp] at hf
    exact hf
  · intro F hF hlimF hp hf u hu
    exact profile_unique hS hT hQ hF hlimF hp (hf 1 one_pos) hu

end

end WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted
