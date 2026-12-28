/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Regularity of a Fourier series from coefficient decay

The exponential at integer frequency $n$ has absolute value one on the real line, and
differentiating it introduces a factor $in$. Thus each available power of summable decay
controls another derivative of the sum.
-/

public section

namespace FourierSeries

open Complex Filter
open scoped Topology

private theorem norm_character (n : ℤ) (x : ℝ) : ‖exp (I * n * x)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem summable_norm_of_decay {c : ℤ → ℂ} {C α : ℝ} (hα : 1 < α)
    (hc : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ C / |(n : ℝ)| ^ α) : Summable (‖c ·‖) := by
  apply Summable.of_norm_bounded_eventually ((Real.summable_abs_int_rpow hα).mul_left C)
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  simpa [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv] using hc n hn

private theorem term_deriv (c : ℂ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * exp (I * n * y)) ((I * n * c) * exp (I * n * x)) x := by
  have h := (hasDerivAt_exp _).comp (x : ℂ) ((hasDerivAt_id _).const_mul (I * n))
  convert! (h.const_mul c).comp_ofReal using 1
  simp
  ring

/-- `Summable ‖c‖` follows from `Summable ‖I n c n‖`: `‖c n‖ ≤ ‖I n c n‖` for `n ≠ 0`. -/
private theorem summable_of_moment {c : ℤ → ℂ} (hd : Summable fun n : ℤ ↦ ‖I * n * c n‖) :
    Summable (‖c ·‖) := by
  apply Summable.of_norm_bounded_eventually hd
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have : ‖I * n * c n‖ = |(n : ℝ)| * ‖c n‖ := by simp [← Complex.ofReal_intCast]
  rw [norm_norm, this]
  nlinarith [norm_nonneg (c n)]

private theorem summable_pointwise {c : ℤ → ℂ} (hc : Summable (‖c ·‖)) (x : ℝ) :
    Summable (fun n ↦ c n * exp (I * n * x)) :=
  hc.of_norm_bounded fun n ↦ by simp [norm_character]

/-- **Uniform convergence under power decay of Fourier coefficients.** Let $(c_n)_{n\in\mathbb Z}$
be complex numbers. If $\alpha>1$ and $|c_n|\le C/|n|^\alpha$ for every nonzero $n$, with $C$
a real constant, the series $\sum_n c_n e^{inx}$ is absolutely convergent at every real $x$.
Its finite subsums converge uniformly on the real line to a continuous function, with no bound
required on $c_0$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Proposition 11.8.4, p. 196,
https://www.jirka.org/ra/. Lebl assumes $C>1$ and uses symmetric partial sums; the form for
any real bound $C$ and convergence over all finite index sets is derived here. -/
theorem uniform_fourier_of_power_decay {c : ℤ → ℂ} {C α : ℝ} (hα : 1 < α)
    (hc : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ C / |(n : ℝ)| ^ α) :
    (∀ x : ℝ, Summable fun n : ℤ ↦ ‖c n * exp (I * n * x)‖) ∧
    TendstoUniformly (fun s : Finset ℤ ↦ fun x : ℝ ↦ ∑ n ∈ s, c n * exp (I * n * x))
      (fun x : ℝ ↦ ∑' n : ℤ, c n * exp (I * n * x)) atTop ∧
    Continuous (fun x : ℝ ↦ ∑' n : ℤ, c n * exp (I * n * x)) := by
  have hs := summable_norm_of_decay hα hc
  have hb (n : ℤ) (x : ℝ) : ‖c n * exp (I * n * x)‖ ≤ ‖c n‖ := by simp [norm_character]
  exact ⟨fun x ↦ by simpa [norm_mul, norm_character] using hs, tendstoUniformly_tsum hs hb,
    continuous_tsum (fun n ↦ by fun_prop) hs hb⟩

/-- **Termwise differentiation of a Fourier series with summable first moment.** For complex
coefficients $(c_n)_{n\in\mathbb Z}$ assume that $\sum_n|in c_n|$ is finite; then $\sum_n|c_n|$
is finite too, since $|c_n|\le|in c_n|$ for $n\ne0$. At each real $x$, the derivative of the
sum of $c_n e^{inx}$ is $\sum_n(in c_n)e^{inx}$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, proof of Proposition 11.8.5, p. 196,
https://www.jirka.org/ra/, where both $\sum_n|c_n|$ and $\sum_n|in c_n|$ are finite; that
argument is the special case of this statement. The version stated in terms of a summable
majorant rather than a power bound, needing only the first-moment majorant, is derived
here. -/
theorem hasDerivAt_fourier_of_summable_moment {c : ℤ → ℂ}
    (hd : Summable fun n : ℤ ↦ ‖I * n * c n‖) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' n : ℤ, c n * exp (I * n * y))
      (∑' n : ℤ, (I * n * c n) * exp (I * n * x)) x := by
  exact hasDerivAt_tsum hd (fun n y ↦ term_deriv (c n) n y)
    (fun n y ↦ by simp [norm_character]) (summable_pointwise (summable_of_moment hd) 0) x

/-- **Smoothness to order $k$ from power decay.** Let $k$ be a nonnegative integer. If complex
numbers $(c_n)_{n\in\mathbb Z}$ satisfy $|c_n|\le C/|n|^\alpha$ for every nonzero integer
$n$, where $C$ is real and $\alpha>k+1$, then $x\mapsto\sum_n c_ne^{inx}$ is $k$ times
continuously differentiable on the real line.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Proposition 11.8.5 and the paragraph
following its proof, p. 196, https://www.jirka.org/ra/. The proposition treats $C^1$ with
$C,\alpha>2$; the following paragraph gives the $C^k$ conclusion for some bound $C$ and
$\alpha>k+1$. The $k=0$ case is also covered here, by the continuity conclusion of Proposition
11.8.4. -/
theorem contDiff_fourier_of_power_decay (k : ℕ) {c : ℤ → ℂ} {C α : ℝ} (hα : k + 1 < α)
    (hc : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ C / |(n : ℝ)| ^ α) :
    ContDiff ℝ k (fun x : ℝ ↦ ∑' n : ℤ, c n * exp (I * n * x)) := by
  induction k generalizing c C α with
  | zero =>
    exact contDiff_zero.mpr (uniform_fourier_of_power_decay (by simpa using hα) hc).2.2
  | succ k ih =>
    let d := fun n : ℤ ↦ I * n * c n
    have hα' : (k : ℝ) + 1 < α - 1 := by push_cast at hα; linarith
    have hdec (n : ℤ) (hn : n ≠ 0) : ‖d n‖ ≤ C / |(n : ℝ)| ^ (α - 1) := by
      have hn' : |(n : ℝ)| ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hn
      calc
        ‖d n‖ = |(n : ℝ)| * ‖c n‖ := by simp [d, ← Complex.ofReal_intCast]
        _ ≤ |(n : ℝ)| * (C / |(n : ℝ)| ^ α) := by gcongr; exact hc n hn
        _ = C / |(n : ℝ)| ^ (α - 1) := by rw [Real.rpow_sub_one hn', div_div_eq_mul_div]; ring
    have ha1 : 1 < α - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hder := hasDerivAt_fourier_of_summable_moment (summable_norm_of_decay ha1 hdec)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hder x).differentiableAt, by simp, ?_⟩
    simpa only [funext fun x ↦ (hder x).deriv] using ih hα' hdec

end FourierSeries
