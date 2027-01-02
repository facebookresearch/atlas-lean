/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Energy of an equatorial Kelvin wave coupled to dispersive modes

In the reduced model for topographic resonance, `K t x` takes slow time first and phase
second. A mode `j : Fin m` has physical frequency `j.val + 1`. Its contribution to the
wave energy balance cancels the change in its own energy.
-/

open Set MeasureTheory Real
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace Kelvin

variable {m : ℕ}

/-- One full period in the phase variable. -/
abbrev P : ℝ := 2 * π

/-- The positive harmonic $e^{i(j+1)x}$ for a zero-based mode index $j$. -/
def wave (j : Fin m) (x : ℝ) : ℂ := Complex.exp (Complex.I * (j.val + 1 : ℂ) * x)

/-- The Fourier coefficient of the real wave at time $t$ and physical frequency $j+1$.
`fourierCoeffOn` integrates against the negative harmonic and divides by $2\pi$. -/
def coeff (K : ℝ → ℝ → ℝ) (t : ℝ) (j : Fin m) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun x => (K t x : ℂ)) ((j.val : ℤ) + 1)

private lemma coeff_integral (K : ℝ → ℝ → ℝ) (t : ℝ) (j : Fin m) :
    coeff K t j = (∫ x in (0 : ℝ)..P, (K t x : ℂ) * conj (wave j x)) / (P : ℂ) := by
  rw [coeff, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [fourier_neg, smul_eq_mul, mul_comm, fourier_coe_apply, wave]
  congr 3
  push_cast
  field_simp [Real.pi_ne_zero]

private def force (K : ℝ → ℝ → ℝ) (R : Fin m → ℝ → ℂ) (c : Fin m → ℝ)
    (t x : ℝ) (j : Fin m) : ℝ :=
  K t x * ((c j : ℂ) * (R j t * wave j x + conj (R j t) * conj (wave j x))).re

/-- The phase integral of the Kelvin energy density $K^2/2$ plus $2\pi$ times the sum of
the squared moduli of the dispersive amplitudes at time $t$. -/
def energy (K : ℝ → ℝ → ℝ) (R : Fin m → ℝ → ℂ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..P, K t x ^ 2 / 2) + P * ∑ j, ‖R j t‖ ^ 2

private lemma exchange (K : ℝ → ℝ → ℝ) (R : Fin m → ℝ → ℂ) (c : Fin m → ℝ) (t : ℝ)
    (hk : Continuous (K t)) (j : Fin m) :
    (∫ x in (0 : ℝ)..P, force K R c t x j) +
      P * (2 * inner ℝ (R j t) (-(c j : ℂ) * coeff K t j)) = 0 := by
  let w (x : ℝ) := (K t x : ℂ) * conj (wave j x)
  let A := (c j : ℂ) * conj (R j t)
  have cont : Continuous (fun x => A * w x) := by unfold w wave; fun_prop
  have e : (fun x => force K R c t x j) = fun x => 2 * Complex.reCLM (A * w x) := by
    funext x
    simp [force, A, w, Complex.mul_re, Complex.mul_im]
    ring
  have hinner : inner ℝ (R j t) (-(c j : ℂ) * coeff K t j) =
      (-(c j : ℂ) * coeff K t j * conj (R j t)).re := by
    exact (real_inner_eq_re_inner ℂ _ _).trans (congrArg RCLike.re (RCLike.inner_apply _ _))
  rw [e, intervalIntegral.integral_const_mul,
    Complex.reCLM.intervalIntegral_comp_comm (cont.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hinner, coeff_integral]
  change 2 * (A * ∫ x in (0 : ℝ)..P, w x).re + P * (2 * _) = 0
  rw [← mul_div_assoc, div_mul_eq_mul_div, Complex.div_ofReal_re]
  have hP : P ≠ 0 := Real.two_pi_pos.ne'
  field_simp
  simp [A, w, Complex.mul_re, Complex.mul_im]
  ring

-- Evaluation at one is an isometry on scalar derivatives, so it commutes with integration.
private lemma regular {I : Set ℝ} {a b t : ℝ} (ho : IsOpen I) (ht : t ∈ I)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) (I ×ˢ univ)) :
    HasDerivAt (fun s => ∫ x in a..b, f s x) (∫ x in a..b, deriv (fun s => f s x) t) t := by
  have integralD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := a) (b := b) (ho.mem_nhds ht) (hf.mono fun _ h => ⟨h.1, mem_univ _⟩)
  apply integralD.hasDerivAt.congr_deriv
  let ev := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry
  exact (ev.intervalIntegral_comp_comm (a := a) (b := b) (μ := volume)
    (fun x => fderiv ℝ (fun s => f s x) t)).symm

/-- **Energy conservation for an equatorial Kelvin wave coupled to dispersive modes.**
Let $I$ be an open interval of slow time and $m \ge 1$. The real amplitude $K(t,x)$
is jointly $C^1$ on $I \times \mathbb R$ and $2\pi$-periodic in phase $x$. For real
couplings $c_j$, let the complex amplitudes $R_j$ and the wave satisfy

$$
\partial_t K + \partial_x(K^2/2) = \sum_{j=1}^m c_j(R_j e^{ijx}+\overline{R_j} e^{-ijx}),
\qquad R'_j = -c_j \widehat K_j,
$$

where $\widehat K_j(t) = \frac{1}{2\pi}\int_0^{2\pi} K(t,x)e^{-ijx}\,dx$.
Then $\int_0^{2\pi} K(t,x)^2/2\,dx + 2\pi\sum_{j=1}^m |R_j(t)|^2$ has the same value at any
two times in $I$ (including $m = 0$, where the sum is empty and the PDE reduces to the inviscid
Burgers equation; the cited model takes $m \ge 1$). The physical indices $1,\ldots,m$ correspond
to `j.val + 1` for `j : Fin m`.

Source: A. J. Majda, R. R. Rosales, E. G. Tabak and C. V. Turner, *Interaction of Large-Scale
Equatorial Waves and Dispersion of Kelvin Waves through Topographic Resonances*, Journal of
the Atmospheric Sciences 56 (1999), pp. 4120–4123, §§2b–2c after (2.14), §2d (2.15), §3
(3.1)–(3.2) on p. 4122, and §3a before (3.4) and (3.4)–(3.5) on p. 4123 (not read; unverified) -/
theorem conservation (I : Set ℝ) (ho : IsOpen I) (hc : IsPreconnected I)
    (K : ℝ → ℝ → ℝ) (R : Fin m → ℝ → ℂ) (c : Fin m → ℝ)
    (smooth : ContDiffOn ℝ 1 (Function.uncurry K) (I ×ˢ univ))
    (period : ∀ t ∈ I, Function.Periodic (K t) P)
    (pde : ∀ t ∈ I, ∀ x, ((deriv (fun s => K s x) t + deriv (fun y => K t y ^ 2 / 2) x : ℝ) : ℂ) =
      ∑ j, (c j : ℂ) * (R j t * wave j x + conj (R j t) * conj (wave j x)))
    (ode : ∀ t ∈ I, ∀ j, HasDerivAt (R j) (-(c j : ℂ) * coeff K t j) t) :
    ∀ t ∈ I, ∀ u ∈ I, energy K R t = energy K R u := by
  have op := ho.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt (energy K R) 0 t := by
    have space : ContDiff ℝ 1 (K t) := by
      rw [← contDiffOn_univ]
      exact smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)
    have time (x : ℝ) : DifferentiableAt ℝ (fun s => K s x) t :=
      ((smooth.differentiableOn (by norm_num)).differentiableAt (op.mem_nhds ⟨ht, mem_univ x⟩)).comp
        t (differentiableAt_id.prodMk (differentiableAt_const x))
    -- Multiplication by K converts the quadratic flux to the derivative of K³/3.
    have balance (x : ℝ) : deriv (fun s => K s x ^ 2 / 2) t =
        (∑ j, force K R c t x j) - deriv (fun y => K t y ^ 3 / 3) x := by
      have e := congrArg Complex.re (pde t ht x)
      rw [Complex.ofReal_re, ← Complex.reCLM_apply, map_sum] at e
      have kd := (space.differentiable (by norm_num) x).hasDerivAt
      have et := (((time x).hasDerivAt.pow 2).div_const 2).deriv
      have ex := ((kd.pow 3).div_const 3).deriv
      have ef := ((kd.pow 2).div_const 2).deriv
      simp only [Pi.pow_apply] at et ex ef
      rw [et, ex]
      rw [ef] at e
      unfold force
      rw [← Finset.mul_sum]
      simp only [Complex.reCLM_apply] at e
      rw [← e]
      ring
    have hf (j : Fin m) : Continuous (fun x => force K R c t x j) := by
      have := space.continuous
      unfold force wave
      fun_prop
    have pot : ContDiff ℝ 1 (fun x => K t x ^ 3 / 3) := by fun_prop
    have hi := (pot.continuous_deriv le_rfl).intervalIntegrable (μ := volume) (0 : ℝ) P
    have hp : K t P = K t 0 := by simpa only [zero_add] using period t ht 0
    have lhs := regular (a := 0) (b := P) (f := fun s x => K s x ^ 2 / 2) ho ht
      (show ContDiffOn ℝ 1 (fun p => (Function.uncurry K p) ^ 2 / 2) _ by fun_prop)
    simp_rw [balance] at lhs
    have hsum : IntervalIntegrable (fun x => ∑ j, force K R c t x j) volume 0 P :=
      (continuous_finsetSum _ fun j _ => hf j).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hsum hi,
      intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
      intervalIntegral.integral_deriv_eq_sub (fun x _ => pot.differentiable (by norm_num) x) hi,
      hp, sub_self, sub_zero] at lhs
    have rhs := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (ode t ht j).norm_sq).const_mul P
    have full := lhs.add rhs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun j _ => exchange K R c t space.continuous j)] at full
    exact full
  intro t ht u hu
  exact ho.is_const_of_deriv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) ht hu

end Kelvin
