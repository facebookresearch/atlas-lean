/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Recovering holomorphic derivatives from real-axis data

Along the real axis one can differentiate a holomorphic germ any number of times without changing
its derivatives. Thus a vanishing real jet gives a vanishing complex Taylor series. Restricting
instead to the imaginary axis rotates the first derivative by the corresponding factor.
-/

public section

open Set Filter Topology Metric
open scoped ContDiff

namespace Complex

/-- **Real-axis restriction preserves all derivatives of a holomorphic germ.**
Let $f$ be complex analytic near a real point $x$. At every order $n$, the real derivative of
order $n$ of $t\mapsto f(t)$ at $x$ equals the complex derivative of order $n$ of $f$ there.

Source: An identity criterion from real derivatives at zero is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.4,
p. 162. The all-order restriction identity at an arbitrary real point is derived here. -/
theorem iteratedDeriv_restrict_real_axis {f : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ f (x : ℂ))
    (n : ℕ) : iteratedDeriv n (fun t : ℝ => f (t : ℂ)) x = iteratedDeriv n f (x : ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he : deriv (fun t : ℝ => f (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ => deriv f (t : ℂ) := by
      filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually hf.eventually_analyticAt]
        with t ht
      exact ht.differentiableAt.hasDerivAt.comp_ofReal.deriv
    simp only [iteratedDeriv_succ']
    exact (he.iteratedDeriv_eq n).trans (ih hf.deriv)

/-- **A holomorphic function with vanishing real-axis derivatives is zero.**
Suppose $f$ is complex analytic on a connected open set $U$ containing zero. If all derivatives
of its restriction to the real axis vanish at zero, including its value at order zero, then
$f(z)=0$ for all $z\in U$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.4,
p. 162. -/
theorem eqOn_zero_of_real_axis_jet {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (h : ∀ n, iteratedDeriv n (fun t : ℝ => f (t : ℂ)) 0 = 0) : EqOn f (fun _ => 0) U := by
  have hz (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    simpa using (iteratedDeriv_restrict_real_axis (x := 0) (by simpa using hf 0 h0) n).symm.trans
      (h n)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  apply hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc h0
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hzr
  simpa only [hz, smul_zero, tsum_zero] using
    (taylorSeries_eq_on_ball (hf.differentiableOn.mono hsub) hzr).symm

/-- **Smooth restrictions to the real and imaginary axes have matching normalized derivatives.**
For a function $f$ complex analytic near zero, set $h(x)=f(x)$ and $g(y)=-i f(iy)$ on the real
line. Both are infinitely real differentiable at zero, and $h'(0)=g'(0)$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.3, Exercise 11.3.5,
p. 162, for an analytic function on a connected open set containing zero. The local hypothesis
used here suffices by the chain rule and is derived here. -/
theorem smooth_axial_restrictions_eq_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    let h := fun t : ℝ => f (t : ℂ)
    let g := fun t : ℝ => -I * f (I * (t : ℂ))
    ContDiffAt ℝ ∞ h 0 ∧ ContDiffAt ℝ ∞ g 0 ∧ deriv h 0 = deriv g 0 := by
  let G := fun z : ℂ => -I * f (I * z)
  have hG : AnalyticAt ℂ G 0 := by
    have hfi : AnalyticAt ℂ f (I * (0 : ℂ)) := by simpa using hf
    exact analyticAt_const.mul (hfi.fun_comp (analyticAt_const.mul analyticAt_id))
  have hreal (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) : ContDiffAt ℝ ∞ (fun t : ℝ => F (t : ℂ)) 0 := by
    have ha : AnalyticAt ℝ F (ofRealCLM (0 : ℝ)) := by
      simpa only [map_zero] using hF.restrictScalars (𝕜 := ℝ)
    exact (ha.fun_comp (ofRealCLM.analyticAt 0)).contDiffAt
  have hd : HasDerivAt G (deriv f 0) 0 := by
    have hdf : HasDerivAt f (deriv f 0) (I * (0 : ℂ)) := by
      simpa using hf.differentiableAt.hasDerivAt
    have H := ((hdf.comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul I)).const_mul (-I))
    have hval : -I * (deriv f 0 * (I * 1)) = deriv f 0 := by
      calc
        _ = -(I * I) * deriv f 0 := by ring
        _ = _ := by simp
    rw [hval] at H
    exact H
  refine ⟨hreal f hf, hreal G hG, ?_⟩
  change deriv (fun t : ℝ => f (t : ℂ)) 0 = deriv (fun t : ℝ => G (t : ℂ)) 0
  have hdf : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by simpa using hf.differentiableAt.hasDerivAt
  have hdG : HasDerivAt G (deriv f 0) ((0 : ℝ) : ℂ) := by simpa using hd
  exact (hdf.comp_ofReal (z := 0)).deriv.trans (hdG.comp_ofReal (z := 0)).deriv.symm

end Complex
