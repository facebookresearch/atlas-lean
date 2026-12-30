/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ViscositySolution.Comparison
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Generalized solutions of the equation of a value function

An agent moves on the segment $[0, 1]$ at speed at most $1$ and receives the reward $R_0$ at the end
$0$ or $R_1$ at the end $1$, discounted at rate $\rho$: a reward $R$ received at time $\tau$ is
worth $R e^{-\rho \tau}$. Here $V$ stands for its value function, for $\rho \ge 0$ and $R_0, R_1 \ge
0$, and $\rho V = |V'|$ is its dynamic programming equation. Do this equation and the two end values
determine $V$?

Throughout, $\rho$, $R_0$, $R_1$ and $a$ are reals,
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$,
$x_0 = (1 + \log(R_0/R_1)/\rho)/2$ (natural logarithm),
$W_a(x) = \min(R_0 e^{\rho(|x - a| - a)}, R_1 e^{\rho(1 - x)})$ and $b = a + 1 - x_0$; a viscosity
solution is meant with $C^1$ test functions, for the equation $\rho u - |u'| = 0$.

* `exitValue`: the function $V$.
* `exitHamiltonian`: the equation $\rho u - |u'| = 0$, as $F(x, r, p) = \rho r - |p(1)|$.
* `kinkPoint`: the point $x_0$, where the two terms of $V$ are equal when $\rho > 0$ and
  $R_0, R_1 > 0$.
* `zigzag`: the function $W_a$.
* `isGreatest_exitValue`: for $\rho \ge 0$, $R_0, R_1 \ge 0$ and $x \in [0, 1]$, $V(x)$ is the
  largest discounted reward $R_0 e^{-\rho \tau}$ or $R_1 e^{-\rho\tau}$ of a $1$-Lipschitz path
  from $x$ that is at the end $0$ or $1$ at a time $\tau \ge 0$.
* `exitValue_isViscositySolution_unique`: for $\rho > 0$, $R_1 e^{-\rho} \le R_0$ and
  $R_0 e^{-\rho} \le R_1$, $V$ is a viscosity solution on $(0, 1)$ with $V(0) = R_0$ and
  $V(1) = R_1$, and the only one that is continuous on $[0, 1]$ with these end values.
* `zigzag_solves_off_two_points`: for $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and
  $0 \le a < x_0$, $W_a$ is Lipschitz on $[0, 1]$ with $W_a(0) = R_0$ and $W_a(1) = R_1$, solves
  $\rho W_a = |W_a'|$ at every point of $(0, 1)$ other than $a$ and $b$, and different $a$ give
  different functions.
* `zigzag_isViscositySupersolution`: for $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and
  $0 \le a < x_0$, $W_a$ is a viscosity supersolution but not a viscosity subsolution on
  $(0, 1)$, $W_a \ge V$ on $[0, 1]$ and $W_a(b) > V(b)$.
* `zigzag_traps`: for $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, $W_a$
  increases strictly on $[a, b]$ and decreases strictly on $[b, 1]$; the paths
  $t \mapsto \min(x + t, b)$ from $x \in (a, b]$ and $t \mapsto \max(x - t, b)$ from
  $x \in [b, 1)$ have speed at most $1$, follow nondecreasing values of $W_a$ and stay in $(a, 1)$
  for all $t \ge 0$; and $V > 0$.
* `grid_eq_exitValue_iff`: for $\rho > 0$, $R_1 e^{-\rho} \le R_0$, $R_0 e^{-\rho} \le R_1$ and
  $n \ge 1$, the values $v_k = V(k/n)$, $k = 0, \dots, n$, are the only ones with $v_0 = R_0$,
  $v_n = R_1$ and $v_k = e^{-\rho/n} \max(v_{k-1}, v_{k+1})$ for $0 < k < n$.

**Reading.**

For $\rho > 0$ and the two end conditions $R_1 e^{-\rho} \le R_0$ and $R_0 e^{-\rho} \le R_1$ (at
each end, its reward is at least the other reward discounted over the length $1$), the
equation $\rho u = |u'|$ with the end values $R_0$ and $R_1$ determines the value function $V$ in
the viscosity sense, and the grid with step $1/n$, $n \ge 1$, recovers $V$ at every grid point
without error. For $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, the function
$W_a$ solves the same equation at every point of $(0, 1)$ except $a$ and $b$, and has the same end
values, but it is not the value function: it fails the subsolution test at its peak $b$, lies above
$V$, and an agent that climbs it along the paths above stops at $b$ and never collects a reward,
although $V > 0$.

With $\rho = 1$, $R_0 = R_1 = 1$ and $a = 0.1$: $x_0 = 0.5$, $b = 0.6$, and
$W_a(0.6) = e^{0.4} \approx 1.49$, more than the largest reward $1$, while
$V(0.6) = e^{-0.4} \approx 0.67$. A function that solves the equation at every point of $(0, 1)$
except $a$ and $b$ can thus be far from $V$.

Other dimensions, dynamics or rewards, and learning, are not treated. The exit problem, its equation
and its value function, the value function as the viscosity solution with these end values, the
example of infinitely many Lipschitz solutions off finitely many points, the fact that such
solutions are not viscosity solutions, the wrong control that they give and a grid scheme are from
the work of R. Munos listed below (not read; unverified).

## References

* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992) 1–67, arXiv:math/9207212,
  §2 (Remark 2.5) and §3 (Lemma 3.1, Theorem 3.3 and Example 3.6) (not read; unverified).
* Puterman, *Markov Decision Processes*, Wiley, 1994, Section 6.3; Bellman 1957 (not read;
  unverified).
* R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of Viscosity
  Solutions*, Machine Learning 40, 2000 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolution

open Real Set Filter Topology

/-- **The value function of the exit problem on $[0, 1]$.** For reals $\rho$, $R_0$, $R_1$ and
$x$, $V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$. When $x \in [0, 1]$, $\rho \ge 0$ and
$R_0, R_1 \ge 0$, it is the larger of the two rewards, discounted over the distances to the ends.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for this exit problem and
its value function; the notation is introduced here. -/
noncomputable def exitValue (ρ R₀ R₁ : ℝ) (x : ℝ) : ℝ :=
  max (R₀ * exp (-(ρ * x))) (R₁ * exp (-(ρ * (1 - x))))

/-- **The equation $\rho u - |u'| = 0$ on the line.** For a real $\rho$,
$F(x, r, p) = \rho r - |p(1)|$ for a point $x$, a value $r$ and a gradient $p$, a continuous
linear map from $\mathbb{R}$ to $\mathbb{R}$ whose value $p(1)$ is the slope.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the
Hamilton–Jacobi–Bellman equation of this exit problem; it is the first-order model equation of
Crandall, Ishii and Lions, *User's guide*, Example 3.6 (not read; unverified), with $\gamma = \rho$,
$H(p) = -|p(1)|$ and $f = 0$. The notation is introduced here. -/
def exitHamiltonian (ρ : ℝ) : ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ r p => ρ * r - |p 1|

/-- **The kink point of the value function.** For reals $\rho$, $R_0$ and $R_1$,
$x_0 = (1 + \log(R_0/R_1)/\rho)/2$, with the natural logarithm. For $\rho > 0$ and
$R_0, R_1 > 0$ it is the point where $R_0 e^{-\rho x_0} = R_1 e^{-\rho(1 - x_0)}$.

Source: introduced here. -/
noncomputable def kinkPoint (ρ R₀ R₁ : ℝ) : ℝ := (1 + Real.log (R₀ / R₁) / ρ) / 2

/-- **The zigzag function.** For reals $\rho$, $R_0$, $R_1$, $a$ and $x$,
$W_a(x) = \min(R_0 e^{\rho(|x - a| - a)}, R_1 e^{\rho(1 - x)})$. Under the hypotheses of the results
on it below, $W_a(0) = R_0$ and $W_a(1) = R_1$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the example of
infinitely many Lipschitz solutions off finitely many points. The parametrization by $R_0$, $R_1$
and $a$ is introduced here. -/
noncomputable def zigzag (ρ R₀ R₁ a : ℝ) (x : ℝ) : ℝ :=
  min (R₀ * exp (ρ * (|x - a| - a))) (R₁ * exp (ρ * (1 - x)))

variable {ρ R₀ R₁ : ℝ}

/-! ### General facts -/

-- The two end conditions with `ρ > 0` force both rewards to be nonnegative.
private theorem nonneg_of_ends (hρ : 0 < ρ) (h₀ : R₁ * exp (-ρ) ≤ R₀)
    (h₁ : R₀ * exp (-ρ) ≤ R₁) : 0 ≤ R₀ ∧ 0 ≤ R₁ := by
  have he0 : 0 < exp (-ρ) := exp_pos _
  have he1 : exp (-ρ) < 1 := exp_lt_one_iff.2 (by linarith)
  have h2 : exp (-ρ) * exp (-ρ) < 1 := by nlinarith
  constructor
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h₁ he0.le
    nlinarith [mul_pos_of_neg_of_neg h (sub_neg.2 h2)]
  · by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h₀ he0.le
    nlinarith [mul_pos_of_neg_of_neg h (sub_neg.2 h2)]

-- `x ↦ C e^{s x + d}` has derivative `s C e^{s x + d}`.
private theorem hasDerivAt_exp_affine (C s d x : ℝ) :
    HasDerivAt (fun y => C * exp (s * y + d)) (s * (C * exp (s * x + d))) x := by
  have := (((hasDerivAt_id' x).const_mul s).add_const d).exp.const_mul C
  convert this using 1
  ring

-- Near a point where `W` agrees with `C e^{s y + d}`, `C ≥ 0`, `|s| = ρ`, the equation
-- `ρ W = |W'|` holds classically.
private theorem solves_of_eventuallyEq {W : ℝ → ℝ} {C s d x : ℝ} (hC : 0 ≤ C) (hs : |s| = ρ)
    (hW : W =ᶠ[𝓝 x] fun y => C * exp (s * y + d)) :
    DifferentiableAt ℝ W x ∧ ρ * W x = |deriv W x| := by
  have hd := (hasDerivAt_exp_affine C s d x).congr_of_eventuallyEq hW
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, hW.eq_of_nhds, abs_mul, hs, abs_of_nonneg (by positivity)]

-- If `y ↦ c e^{ρ|y - x|} - φ(y)` has a local minimum at `x` and `φ` is differentiable at `x`,
-- then `|φ'(x)| ≤ ρ c` (the slopes of the two branches at the kink).
private theorem abs_deriv_le_of_isLocalMin {c x : ℝ} {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hmin : IsLocalMin (fun y => c * exp (ρ * |y - x|) - φ y) x) : |deriv φ x| ≤ ρ * c := by
  have hR : HasDerivAt (fun y => c * exp (ρ * y + -(ρ * x)) - φ y)
      (ρ * (c * exp (ρ * x + -(ρ * x))) - deriv φ x) x :=
    (hasDerivAt_exp_affine c ρ _ x).sub hφ.hasDerivAt
  have hL : HasDerivAt (fun y => c * exp (-ρ * y + ρ * x) - φ y)
      (-ρ * (c * exp (-ρ * x + ρ * x)) - deriv φ x) x :=
    (hasDerivAt_exp_affine c (-ρ) _ x).sub hφ.hasDerivAt
  have hminR : IsLocalMinOn (fun y => c * exp (ρ * y + -(ρ * x)) - φ y) (Ici x) x := by
    filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with y hy hyx
    have hyx' : x ≤ y := hyx
    have h1 : ρ * |y - x| = ρ * y + -(ρ * x) := by
      rw [abs_of_nonneg (sub_nonneg.2 hyx')]; ring
    have h2 : ρ * |x - x| = ρ * x + -(ρ * x) := by simp
    simp only [h1, h2] at hy
    exact hy
  have hminL : IsLocalMinOn (fun y => c * exp (-ρ * y + ρ * x) - φ y) (Iic x) x := by
    filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with y hy hyx
    have hyx' : y ≤ x := hyx
    have h1 : ρ * |y - x| = -ρ * y + ρ * x := by
      rw [abs_of_nonpos (sub_nonpos.2 hyx')]; ring
    have h2 : ρ * |x - x| = -ρ * x + ρ * x := by simp
    simp only [h1, h2] at hy
    exact hy
  have hc1 : (1 : ℝ) ∈ posTangentConeAt (Ici x) x :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [segment_eq_Icc (by linarith)]; exact Icc_subset_Ici_self)
  have hc2 : (-1 : ℝ) ∈ posTangentConeAt (Iic x) x :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [segment_symm, segment_eq_Icc (by linarith)]; exact Icc_subset_Iic_self)
  have k1 := hminR.hasFDerivWithinAt_nonneg hR.hasFDerivAt.hasFDerivWithinAt hc1
  have k2 := hminL.hasFDerivWithinAt_nonneg hL.hasFDerivAt.hasFDerivWithinAt hc2
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, neg_mul,
    add_neg_cancel, neg_add_cancel, exp_zero, mul_one] at k1 k2
  rw [abs_le]
  constructor <;> linarith

-- Supersolutions of `ρ u - |u'| = 0`: a continuous `u` with `u(y) ≤ u(x) e^{ρ|y - x|}` for
-- every `x ∈ Ω` and every `y`.
private theorem isViscositySupersolution_of_le_exp {Ω : Set ℝ} (hΩ : IsOpen Ω) {u : ℝ → ℝ}
    (hu : ContinuousOn u Ω) (hle : ∀ x ∈ Ω, ∀ y, u y ≤ u x * exp (ρ * |y - x|)) :
    IsViscositySupersolution (exitHamiltonian ρ) Ω u := by
  refine ⟨hu.lowerSemicontinuousOn, fun x hx φ hφ hmin => ?_⟩
  have hmin' : IsLocalMin (fun y => u x * exp (ρ * |y - x|) - φ y) x := by
    filter_upwards [hmin.isLocalMin (hΩ.mem_nhds hx)] with y hy
    have hy' : u x - φ x ≤ u y - φ y := hy
    have := hle x hx y
    simp only [sub_self, abs_zero, mul_zero, exp_zero, mul_one]
    linarith
  have h := abs_deriv_le_of_isLocalMin ((hφ.differentiable one_ne_zero) x) hmin'
  change 0 ≤ ρ * u x - |fderiv ℝ φ x 1|
  have : fderiv ℝ φ x 1 = deriv φ x := rfl
  rw [this]
  linarith

-- `exitHamiltonian ρ` in the form `γ r + H(p) - f(x)` of the comparison principle.
private theorem exitHamiltonian_eq (ρ : ℝ) : exitHamiltonian ρ =
    fun x r p => ρ * r + (fun p : ℝ →L[ℝ] ℝ => -|p 1|) p - (fun _ : ℝ => (0 : ℝ)) x := by
  funext x r p
  simp [exitHamiltonian, sub_eq_add_neg]

/-! ### The value function -/

-- `V` is continuous.
private theorem continuous_exitValue : Continuous (exitValue ρ R₀ R₁) := by
  unfold exitValue
  fun_prop

-- The end values of `V` under the two end conditions.
private theorem exitValue_zero (h₀ : R₁ * exp (-ρ) ≤ R₀) : exitValue ρ R₀ R₁ 0 = R₀ := by
  simp [exitValue, h₀]

private theorem exitValue_one (h₁ : R₀ * exp (-ρ) ≤ R₁) : exitValue ρ R₀ R₁ 1 = R₁ := by
  simp [exitValue, h₁]

-- `V(y) ≤ V(x) e^{ρ|y - x|}` for nonnegative rewards and `ρ ≥ 0`.
private theorem exitValue_le_exp (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (x y : ℝ) :
    exitValue ρ R₀ R₁ y ≤ exitValue ρ R₀ R₁ x * exp (ρ * |y - x|) := by
  have hd : 0 ≤ ρ * |y - x| := mul_nonneg hρ (abs_nonneg _)
  have e0 : R₀ * exp (-(ρ * y)) ≤ R₀ * exp (-(ρ * x)) * exp (ρ * |y - x|) := by
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hR₀
    nlinarith [neg_abs_le (y - x), le_abs_self (y - x)]
  have e1 : R₁ * exp (-(ρ * (1 - y))) ≤ R₁ * exp (-(ρ * (1 - x))) * exp (ρ * |y - x|) := by
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hR₁
    nlinarith [neg_abs_le (y - x), le_abs_self (y - x)]
  have hpos : 0 ≤ exp (ρ * |y - x|) := (exp_pos _).le
  unfold exitValue
  rw [max_mul_of_nonneg _ _ hpos]
  exact max_le_max e0 e1

-- `V` is a viscosity subsolution: at a local maximum of `V - φ` an active branch `u_i` has
-- `u_i - φ` with a local maximum, so `φ'(x) = u_i'(x) = ∓ρ u_i(x)`.
private theorem exitValue_isViscositySubsolution (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsViscositySubsolution (exitHamiltonian ρ) Ω (exitValue ρ R₀ R₁) := by
  refine ⟨continuous_exitValue.continuousOn.upperSemicontinuousOn, fun x hx φ hφ hmax => ?_⟩
  have hmax' := hmax.isLocalMax (hΩ.mem_nhds hx)
  have hφd : HasDerivAt φ (deriv φ x) x := ((hφ.differentiable one_ne_zero) x).hasDerivAt
  change ρ * exitValue ρ R₀ R₁ x - |fderiv ℝ φ x 1| ≤ 0
  have hfd : fderiv ℝ φ x 1 = deriv φ x := rfl
  rw [hfd]
  -- the branch `C e^{s y + d}` active at `x`
  have key : ∀ C s d : ℝ, 0 ≤ C → |s| = ρ →
      (∀ y, C * exp (s * y + d) ≤ exitValue ρ R₀ R₁ y) →
      exitValue ρ R₀ R₁ x = C * exp (s * x + d) →
      ρ * exitValue ρ R₀ R₁ x - |deriv φ x| ≤ 0 := by
    intro C s d hC hs hle heq
    have hloc : IsLocalMax (fun y => C * exp (s * y + d) - φ y) x := by
      filter_upwards [hmax'] with y hy
      have hy' : exitValue ρ R₀ R₁ y - φ y ≤ exitValue ρ R₀ R₁ x - φ x := hy
      have := hle y
      change C * exp (s * y + d) - φ y ≤ C * exp (s * x + d) - φ x
      linarith
    have h0 := hloc.hasDerivAt_eq_zero ((hasDerivAt_exp_affine C s d x).sub hφd)
    have : deriv φ x = s * (C * exp (s * x + d)) := by linarith
    rw [this, heq, abs_mul, hs, abs_of_nonneg (by positivity)]
    simp
  rcases le_total (R₁ * exp (-(ρ * (1 - x)))) (R₀ * exp (-(ρ * x))) with h | h
  · refine key R₀ (-ρ) 0 hR₀ (by rw [abs_neg, abs_of_nonneg hρ]) (fun y => ?_) ?_
    · have : R₀ * exp (-ρ * y + 0) = R₀ * exp (-(ρ * y)) := by ring_nf
      rw [this]; exact le_max_left _ _
    · rw [show -ρ * x + 0 = -(ρ * x) by ring]; exact max_eq_left h
  · refine key R₁ ρ (-ρ) hR₁ (abs_of_nonneg hρ) (fun y => ?_) ?_
    · have : R₁ * exp (ρ * y + -ρ) = R₁ * exp (-(ρ * (1 - y))) := by ring_nf
      rw [this]; exact le_max_right _ _
    · rw [show ρ * x + -ρ = -(ρ * (1 - x)) by ring]; exact max_eq_right h

-- `V` is a viscosity solution on every open set.
private theorem exitValue_isViscositySolution (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {Ω : Set ℝ} (hΩ : IsOpen Ω) :
    IsViscositySolution (exitHamiltonian ρ) Ω (exitValue ρ R₀ R₁) :=
  ⟨exitValue_isViscositySubsolution hρ hR₀ hR₁ hΩ,
    isViscositySupersolution_of_le_exp hΩ continuous_exitValue.continuousOn
      fun x _ y => exitValue_le_exp hρ hR₀ hR₁ x y⟩

/-- **For $\rho \ge 0$, $R_0, R_1 \ge 0$ and $x \in [0, 1]$, the largest discounted reward of a
path of speed at most $1$ from $x$ that is at an end at some time is
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$.** Let $\rho \ge 0$, $R_0, R_1 \ge 0$ and
$x \in [0, 1]$. Consider every $1$-Lipschitz path $p : \mathbb{R} \to \mathbb{R}$ with
$p(0) = x$ and every time $\tau \ge 0$, with the reward $R_0 e^{-\rho\tau}$ if $p(\tau) = 0$ and
$R_1 e^{-\rho\tau}$ if $p(\tau) = 1$. The largest of these rewards exists and equals $V(x)$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for this exit problem and
its value function; the statement over every path of speed at most $1$ and every time at an end, and
its proof, are derived here. -/
theorem isGreatest_exitValue (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    IsGreatest {r | ∃ (p : ℝ → ℝ) (τ : ℝ), LipschitzWith 1 p ∧ p 0 = x ∧ 0 ≤ τ ∧
      ((p τ = 0 ∧ r = R₀ * exp (-(ρ * τ))) ∨ (p τ = 1 ∧ r = R₁ * exp (-(ρ * τ))))}
      (exitValue ρ R₀ R₁ x) := by
  obtain ⟨hx0, hx1⟩ := hx
  refine ⟨?_, ?_⟩
  · rcases le_total (R₁ * exp (-(ρ * (1 - x)))) (R₀ * exp (-(ρ * x))) with h | h
    · refine ⟨fun t => x - t, x, LipschitzWith.of_dist_le_mul fun s t => ?_, by simp, hx0,
        Or.inl ⟨by simp, max_eq_left h⟩⟩
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show x - s - (x - t) = -(s - t) by ring, abs_neg]
    · refine ⟨fun t => x + t, 1 - x, LipschitzWith.of_dist_le_mul fun s t => ?_, by simp,
        by linarith, Or.inr ⟨by ring, max_eq_right h⟩⟩
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
        show x + s - (x + t) = s - t by ring]
  · rintro r ⟨p, τ, hp, hp0, hτ, hr⟩
    have hdist : |p τ - x| ≤ τ := by
      have := hp.dist_le_mul τ 0
      rwa [Real.dist_eq, Real.dist_eq, hp0, NNReal.coe_one, one_mul, sub_zero,
        abs_of_nonneg hτ] at this
    rcases hr with ⟨hpτ, rfl⟩ | ⟨hpτ, rfl⟩
    · rw [hpτ, zero_sub, abs_neg, abs_of_nonneg hx0] at hdist
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hR₀
    · rw [hpτ, abs_of_nonneg (by linarith)] at hdist
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hR₁

/-- **For $\rho > 0$, $R_1 e^{-\rho} \le R_0$ and $R_0 e^{-\rho} \le R_1$, the function
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$ is the only viscosity solution of
$\rho u - |u'| = 0$ on $(0, 1)$ that is continuous on $[0, 1]$ with $u(0) = R_0$ and
$u(1) = R_1$.** Let $\rho > 0$ and $R_0$, $R_1$ be reals with $R_1 e^{-\rho} \le R_0$ and
$R_0 e^{-\rho} \le R_1$. Viscosity solutions are meant with $C^1$ test functions. Then:

1. $V$ is continuous, $V(0) = R_0$ and $V(1) = R_1$;
2. $V$ is a viscosity solution of $\rho u - |u'| = 0$ on $(0, 1)$;
3. every function $u$ which is continuous on $[0, 1]$, has $u(0) = R_0$ and $u(1) = R_1$, and is
   a viscosity solution of $\rho u - |u'| = 0$ on $(0, 1)$ equals $V$ on $[0, 1]$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the value function of
this exit problem as the viscosity solution with these end values; the end conditions and the proofs
are derived here, except for the cases below. Item 3 is the uniqueness for the Dirichlet problem for
$\gamma u + H(Du) = f(x)$, cited as (Crandall, Ishii and Lions, *User's guide*, Theorem 3.3,
first-order model case of Example 3.6) (not read; unverified), with $\gamma = \rho$,
$H(p) = -|p(1)|$, $f = 0$ and the bounded open set $(0, 1)$. For $R_0, R_1 > 0$, item 2 also follows
from the example cited as (Crandall, Ishii and Lions, *User's guide*, Remark 2.5) (not read;
unverified), that $-|y|$ is a viscosity solution of $(s')^2 - 1 = 0$ on $\mathbb{R}$: with
$x_0 = (1 + \log(R_0/R_1)/\rho)/2$ and $c = V(x_0) > 0$, the change of variables
$u(x) = c e^{-\rho s(x - x_0)}$ turns $s(y) = -|y|$ into $V$, and the viscosity solutions of
$(s')^2 - 1 = 0$ into those of $\rho u - |u'| = 0$ (not formalized). -/
theorem exitValue_isViscositySolution_unique (hρ : 0 < ρ) (h₀ : R₁ * exp (-ρ) ≤ R₀)
    (h₁ : R₀ * exp (-ρ) ≤ R₁) :
    Continuous (exitValue ρ R₀ R₁) ∧ exitValue ρ R₀ R₁ 0 = R₀ ∧ exitValue ρ R₀ R₁ 1 = R₁ ∧
      IsViscositySolution (exitHamiltonian ρ) (Ioo 0 1) (exitValue ρ R₀ R₁) ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 1) → u 0 = R₀ → u 1 = R₁ →
        IsViscositySolution (exitHamiltonian ρ) (Ioo 0 1) u →
        EqOn u (exitValue ρ R₀ R₁) (Icc 0 1) := by
  obtain ⟨hR₀, hR₁⟩ := nonneg_of_ends hρ h₀ h₁
  have hV := exitValue_isViscositySolution hρ.le hR₀ hR₁ (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
  refine ⟨continuous_exitValue, exitValue_zero h₀, exitValue_one h₁, hV,
    fun u hu hu0 hu1 hsol => ?_⟩
  rw [exitHamiltonian_eq] at hsol hV
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  have key := eqOn_of_isViscositySolution isOpen_Ioo (Metric.isBounded_Ioo 0 1) hρ
    (fun p : ℝ →L[ℝ] ℝ => -|p 1|) (f := fun _ => 0) continuousOn_const (by rwa [hcl])
    (by rw [hcl]; exact continuous_exitValue.continuousOn) hsol hV (by
      intro y hy
      rw [frontier_Ioo zero_lt_one] at hy
      rcases hy with rfl | rfl
      · rw [hu0, exitValue_zero h₀]
      · rw [hu1, exitValue_one h₁])
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [hu0, exitValue_zero h₀]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [hu1, exitValue_one h₁]
  exact key ⟨hy0, hy1⟩

/-! ### The zigzag functions -/

-- `R₁ = R₀ e^{ρ(1 - 2 x₀)}` at the kink point `x₀`.
private theorem eq_mul_exp_kinkPoint (hρ : ρ ≠ 0) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) :
    R₁ = R₀ * exp (ρ * (1 - 2 * kinkPoint ρ R₀ R₁)) := by
  have : ρ * (1 - 2 * kinkPoint ρ R₀ R₁) = -Real.log (R₀ / R₁) := by
    unfold kinkPoint
    field_simp
    ring
  rw [this, exp_neg, exp_log (div_pos hR₀ hR₁)]
  field_simp

-- The facts on `b`, `R₁` and the exponential form `W_a = R₀ e^{ρ m(x)}` used throughout.
private theorem zigzag_facts (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁) {a b : ℝ}
    (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁) (hb : b = a + 1 - kinkPoint ρ R₀ R₁) :
    0 < R₁ ∧ a < b ∧ b < 1 ∧ R₁ * exp (-ρ) < R₀ ∧
      (∀ x, R₁ * exp (ρ * (1 - x)) = R₀ * exp (ρ * (2 * b - 2 * a - x))) ∧
      ∀ x, zigzag ρ R₀ R₁ a x = R₀ * exp (ρ * min (|x - a| - a) (2 * b - 2 * a - x)) := by
  have hR₁ : 0 < R₁ := lt_of_le_of_lt (by positivity) h₁
  have hk := eq_mul_exp_kinkPoint hρ.ne' hR₀ hR₁
  set x₀ := kinkPoint ρ R₀ R₁
  have hx₀ : x₀ < 1 := by
    rw [hk] at h₁
    have := (mul_lt_mul_iff_of_pos_left hR₀).1 h₁
    rw [exp_lt_exp] at this
    nlinarith
  have hkx : ∀ x, R₁ * exp (ρ * (1 - x)) = R₀ * exp (ρ * (2 * b - 2 * a - x)) := by
    intro x
    rw [hk, mul_assoc, ← exp_add, hb]
    congr 2
    ring
  refine ⟨hR₁, by linarith, by linarith, ?_, hkx, fun x => ?_⟩
  · rw [hk, mul_assoc, ← exp_add]
    refine mul_lt_of_lt_one_right hR₀ (exp_lt_one_iff.2 ?_)
    nlinarith
  · have hmono : Monotone fun t => R₀ * exp (ρ * t) := fun s t hst =>
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hρ.le)) hR₀.le
    unfold zigzag
    rw [hkx]
    exact (hmono.map_min).symm

-- The three pieces of `W_a`.
private theorem zigzag_pieces (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁) (hb : b = a + 1 - kinkPoint ρ R₀ R₁) :
    (∀ x ≤ a, zigzag ρ R₀ R₁ a x = R₀ * exp (-(ρ * x))) ∧
      (∀ x ∈ Icc a b, zigzag ρ R₀ R₁ a x = R₀ * exp (ρ * (x - 2 * a))) ∧
      ∀ x, b ≤ x → zigzag ρ R₀ R₁ a x = R₀ * exp (ρ * (2 * b - 2 * a - x)) := by
  obtain ⟨-, hab, -, -, -, hW⟩ := zigzag_facts hρ hR₀ h₁ ha hax hb
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hW, abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    congr 2
    ring
  · rw [hW, abs_of_nonneg (by linarith [hx.1]), min_eq_left (by linarith [hx.2])]
    congr 2
    ring
  · rw [hW, abs_of_nonneg (by linarith), min_eq_right (by linarith)]

-- `W_a(y) ≤ W_a(x) e^{ρ|y - x|}`.
private theorem zigzag_le_exp (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁) (hb : b = a + 1 - kinkPoint ρ R₀ R₁)
    (x y : ℝ) : zigzag ρ R₀ R₁ a y ≤ zigzag ρ R₀ R₁ a x * exp (ρ * |y - x|) := by
  obtain ⟨-, -, -, -, -, hW⟩ := zigzag_facts hρ hR₀ h₁ ha hax hb
  rw [hW, hW, mul_assoc, ← exp_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hρ.le)) hR₀.le
  rw [← min_add_add_right]
  refine min_le_min ?_ ?_
  · linarith [abs_sub_le y x a]
  · linarith [neg_abs_le (y - x)]

-- `W_a` is continuous.
private theorem continuous_zigzag (a : ℝ) : Continuous (zigzag ρ R₀ R₁ a) := by
  unfold zigzag
  fun_prop

/-- **For $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, the zigzag $W_a$ is
Lipschitz on $[0, 1]$, has $W_a(0) = R_0$ and $W_a(1) = R_1$, satisfies $\rho W_a = |W_a'|$ at
every point of $(0, 1)$ other than $a$ and $b = a + 1 - x_0$, and different such $a$ give
different functions.** Let $\rho > 0$, $R_0 > 0$ and $R_1 > R_0 e^{-\rho}$, let
$x_0 = (1 + \log(R_0/R_1)/\rho)/2$ with the natural logarithm, let $0 \le a < x_0$ and
$b = a + 1 - x_0$, and let $W_c(x) = \min(R_0 e^{\rho(|x - c| - c)}, R_1 e^{\rho(1 - x)})$ for
every real $c$. Then:

1. $a < b < 1$;
2. $W_a$ is Lipschitz on $[0, 1]$, $W_a(0) = R_0$ and $W_a(1) = R_1$;
3. $W_a(x) = R_0 e^{-\rho x}$ for $x \in [0, a]$, $W_a(x) = R_0 e^{\rho(x - 2a)}$ for
   $x \in [a, b]$, and $W_a(x) = R_0 e^{\rho(2b - 2a - x)}$ for $x \in [b, 1]$;
4. at every $x \in (0, 1)$ with $x \ne a$ and $x \ne b$, $W_a$ is differentiable and
   $\rho W_a(x) = |W_a'(x)|$;
5. for every $a'$ with $0 \le a' < x_0$ and $W_{a'} = W_a$, $a' = a$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the example of
infinitely many Lipschitz solutions off finitely many points. The parametrization by $R_0$, $R_1$
and $a$, the points $a$ and $b$, the hypotheses and the proofs are derived here. -/
theorem zigzag_solves_off_two_points (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁)
    (hb : b = a + 1 - kinkPoint ρ R₀ R₁) :
    a < b ∧ b < 1 ∧ (∃ L, LipschitzOnWith L (zigzag ρ R₀ R₁ a) (Icc 0 1)) ∧
      zigzag ρ R₀ R₁ a 0 = R₀ ∧ zigzag ρ R₀ R₁ a 1 = R₁ ∧
      (∀ x ∈ Icc 0 a, zigzag ρ R₀ R₁ a x = R₀ * exp (-(ρ * x))) ∧
      (∀ x ∈ Icc a b, zigzag ρ R₀ R₁ a x = R₀ * exp (ρ * (x - 2 * a))) ∧
      (∀ x ∈ Icc b 1, zigzag ρ R₀ R₁ a x = R₀ * exp (ρ * (2 * b - 2 * a - x))) ∧
      (∀ x ∈ Ioo 0 1, x ≠ a → x ≠ b → DifferentiableAt ℝ (zigzag ρ R₀ R₁ a) x ∧
        ρ * zigzag ρ R₀ R₁ a x = |deriv (zigzag ρ R₀ R₁ a) x|) ∧
      ∀ a' ∈ Ico 0 (kinkPoint ρ R₀ R₁), zigzag ρ R₀ R₁ a' = zigzag ρ R₀ R₁ a → a' = a := by
  obtain ⟨hR₁, hab, hb1, -, hk, hW⟩ := zigzag_facts hρ hR₀ h₁ ha hax hb
  obtain ⟨p1, p2, p3⟩ := zigzag_pieces hρ hR₀ h₁ ha hax hb
  have habs : |-ρ| = ρ := by rw [abs_neg, abs_of_pos hρ]
  refine ⟨hab, hb1, ?_, by rw [p1 0 ha]; simp, ?_, fun x hx => p1 x hx.2, p2,
    fun x hx => p3 x hx.1, fun x hx hxa hxb => ?_, fun a' ha' heq => ?_⟩
  · -- locally Lipschitz, hence Lipschitz on the compact `[0, 1]`
    have hl : LipschitzWith 1 (fun x : ℝ => |x - a|) := LipschitzWith.of_dist_le_mul
      fun x y => by
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [sub_sub_sub_cancel_right])
    have hg : ContDiff ℝ 1 (fun t : ℝ => R₀ * exp (ρ * (t - a))) := by fun_prop
    have hk' : ContDiff ℝ 1 (fun x : ℝ => R₁ * exp (ρ * (1 - x))) := by fun_prop
    have hloc : LocallyLipschitz (zigzag ρ R₀ R₁ a) :=
      (hg.locallyLipschitz.comp hl.locallyLipschitz).min hk'.locallyLipschitz
    exact hloc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  · rw [p3 1 hb1.le, ← hk]
    simp
  · rcases lt_or_gt_of_ne hxa with hxa | hxa
    · refine solves_of_eventuallyEq (s := -ρ) (d := 0) hR₀.le habs ?_
      filter_upwards [Iio_mem_nhds hxa] with y hy
      rw [p1 y (le_of_lt hy)]
      congr 2
      ring
    rcases lt_or_gt_of_ne hxb with hxb | hxb
    · refine solves_of_eventuallyEq (s := ρ) (d := -(2 * a * ρ)) hR₀.le (abs_of_pos hρ) ?_
      filter_upwards [Ioo_mem_nhds hxa hxb] with y hy
      rw [p2 y ⟨hy.1.le, hy.2.le⟩]
      congr 2
      ring
    · refine solves_of_eventuallyEq (s := -ρ) (d := ρ * (2 * b - 2 * a)) hR₀.le habs ?_
      filter_upwards [Ioi_mem_nhds hxb] with y hy
      rw [p3 y (le_of_lt hy)]
      congr 2
      ring
  · -- for `a₁ < a₂`, `W_{a₁}(a₂) > R₀ e^{-ρ a₂} = W_{a₂}(a₂)`
    have key : ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ < a₂ → a₂ < kinkPoint ρ R₀ R₁ →
        zigzag ρ R₀ R₁ a₂ a₂ < zigzag ρ R₀ R₁ a₁ a₂ := by
      intro a₁ a₂ h1 h12 h2
      obtain ⟨-, hab₁, -, -, -, hW₁⟩ := zigzag_facts hρ hR₀ h₁ h1 (h12.trans h2) rfl
      obtain ⟨q1, -, -⟩ := zigzag_pieces hρ hR₀ h₁ (h1.trans h12.le) h2 rfl
      rw [q1 a₂ le_rfl, hW₁, abs_of_pos (by linarith)]
      refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) hR₀
      rw [← mul_neg]
      refine mul_lt_mul_of_pos_left (lt_min (by linarith) (by linarith)) hρ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := key a' a ha'.1 hlt hax
      rw [heq] at this
      exact lt_irrefl _ this
    · have := key a a' ha hlt ha'.2
      rw [heq] at this
      exact lt_irrefl _ this

/-- **For $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, the zigzag $W_a$ is a
viscosity supersolution but not a viscosity subsolution of $\rho u - |u'| = 0$ on $(0, 1)$, lies
above $V$ on $[0, 1]$, and $W_a(b) > V(b)$ for $b = a + 1 - x_0$.** Let $\rho > 0$, $R_0 > 0$ and
$R_1 > R_0 e^{-\rho}$, let $x_0 = (1 + \log(R_0/R_1)/\rho)/2$ with the natural logarithm, let
$0 \le a < x_0$ and $b = a + 1 - x_0$, let
$W_a(x) = \min(R_0 e^{\rho(|x - a| - a)}, R_1 e^{\rho(1 - x)})$ and
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$. Viscosity sub- and supersolutions are meant
with $C^1$ test functions. Then:

1. $W_a$ is a viscosity supersolution of $\rho u - |u'| = 0$ on $(0, 1)$;
2. $W_a$ is not a viscosity subsolution of $\rho u - |u'| = 0$ on $(0, 1)$;
3. $V(x) \le W_a(x)$ for every $x \in [0, 1]$;
4. $V(b) < W_a(b)$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the fact that such
solutions are not viscosity solutions; which half of the definition fails, item 4 and the proofs are
derived here, except for the cases below. Item 3 is the comparison principle cited as (Crandall and
Lions; Crandall, Ishii and Lions, *User's guide*, Bull. AMS 1992, Theorem 3.3 in the first-order
model case of Example 3.6, $F(x, r, p) = \gamma r + H(p) - f(x)$ with $\gamma > 0$; proof by
Lemma 3.1's doubling of variables) (not read; unverified), with $\gamma = \rho$, $H(p) = -|p(1)|$
and $f = 0$, applied on $(0, 1)$ to the viscosity subsolution $V$ and the viscosity supersolution
$W_a$. Item 2 also follows from the example cited as (Crandall, Ishii and Lions, *User's guide*,
Remark 2.5) (not read; unverified), that $|y|$ is not a viscosity supersolution of $(s')^2 - 1 = 0$:
near $b$, $W_a(x) = W_a(b) e^{-\rho s(x - b)}$ with $s(y) = |y|$, and this change of variables turns
the viscosity supersolutions of $(s')^2 - 1 = 0$ near $0$ into the viscosity subsolutions of
$\rho u - |u'| = 0$ near $b$ (not formalized). -/
theorem zigzag_isViscositySupersolution (hρ : 0 < ρ) (hR₀ : 0 < R₀)
    (h₁ : R₀ * exp (-ρ) < R₁) {a b : ℝ} (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁)
    (hb : b = a + 1 - kinkPoint ρ R₀ R₁) :
    IsViscositySupersolution (exitHamiltonian ρ) (Ioo 0 1) (zigzag ρ R₀ R₁ a) ∧
      ¬ IsViscositySubsolution (exitHamiltonian ρ) (Ioo 0 1) (zigzag ρ R₀ R₁ a) ∧
      (∀ x ∈ Icc 0 1, exitValue ρ R₀ R₁ x ≤ zigzag ρ R₀ R₁ a x) ∧
      exitValue ρ R₀ R₁ b < zigzag ρ R₀ R₁ a b := by
  obtain ⟨hR₁, hab, hb1, h₀, hk, -⟩ := zigzag_facts hρ hR₀ h₁ ha hax hb
  obtain ⟨p1, p2, p3⟩ := zigzag_pieces hρ hR₀ h₁ ha hax hb
  have hsup : IsViscositySupersolution (exitHamiltonian ρ) (Ioo 0 1) (zigzag ρ R₀ R₁ a) :=
    isViscositySupersolution_of_le_exp isOpen_Ioo (continuous_zigzag a).continuousOn
      fun x _ y => zigzag_le_exp hρ hR₀ h₁ ha hax hb x y
  have hW0 : zigzag ρ R₀ R₁ a 0 = R₀ := by rw [p1 0 ha]; simp
  have hW1 : zigzag ρ R₀ R₁ a 1 = R₁ := by rw [p3 1 hb1.le, ← hk]; simp
  have hWb : zigzag ρ R₀ R₁ a b = R₀ * exp (ρ * (b - 2 * a)) := p2 b ⟨hab.le, le_rfl⟩
  refine ⟨hsup, fun hsub => ?_, fun x hx => ?_, ?_⟩
  · -- the constant test function touches `W_a` from above at `b`
    have hmax : IsLocalMaxOn (fun y => zigzag ρ R₀ R₁ a y - (fun _ => zigzag ρ R₀ R₁ a b) y)
        (Ioo 0 1) b := by
      apply IsLocalMax.isLocalMaxOn
      filter_upwards [Ioo_mem_nhds hab hb1] with y hy
      change zigzag ρ R₀ R₁ a y - zigzag ρ R₀ R₁ a b ≤
        zigzag ρ R₀ R₁ a b - zigzag ρ R₀ R₁ a b
      rw [sub_self, sub_nonpos]
      rcases le_total y b with hyb | hyb
      · rw [p2 y ⟨hy.1.le, hyb⟩, hWb]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hR₀.le
      · rw [p3 y hyb, hWb]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hR₀.le
    have := hsub.2 b ⟨by linarith, hb1⟩ (fun _ => zigzag ρ R₀ R₁ a b) contDiff_const hmax
    have hpos : 0 < zigzag ρ R₀ R₁ a b := by rw [hWb]; positivity
    simp only [exitHamiltonian, fderiv_const_apply, _root_.zero_apply, abs_zero,
      sub_zero] at this
    nlinarith
  · -- the comparison principle with `V` as subsolution and `W_a` as supersolution
    have hsub := exitValue_isViscositySubsolution hρ.le hR₀.le hR₁.le
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    have hsup' := hsup
    rw [exitHamiltonian_eq] at hsub hsup'
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    have key := le_of_isViscositySubsolution_of_isViscositySupersolution isOpen_Ioo
      (Metric.isBounded_Ioo 0 1) hρ (fun p : ℝ →L[ℝ] ℝ => -|p 1|) (f := fun _ => 0)
      continuousOn_const (by rw [hcl]; exact continuous_exitValue.continuousOn)
      (by rw [hcl]; exact (continuous_zigzag a).continuousOn) hsub hsup' (by
        intro y hy
        rw [frontier_Ioo zero_lt_one] at hy
        rcases hy with rfl | rfl
        · rw [hW0, exitValue_zero h₀.le]
        · rw [hW1, exitValue_one h₁.le])
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [hW0, exitValue_zero h₀.le]
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [hW1, exitValue_one h₁.le]
    exact key x ⟨hx0, hx1⟩
  · refine max_lt ?_ ?_
    · rw [hWb]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by nlinarith)) hR₀
    · rw [hWb, show b - 2 * a = 2 * b - 2 * a - b by ring, ← hk]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by nlinarith)) hR₁

/-- **For $\rho > 0$, $R_0 > 0$, $R_0 e^{-\rho} < R_1$ and $0 \le a < x_0$, the zigzag $W_a$
increases strictly on $[a, b]$ and decreases strictly on $[b, 1]$ for $b = a + 1 - x_0$, the
paths $\min(x + t, b)$ from $x \in (a, b]$ and $\max(x - t, b)$ from $x \in [b, 1)$ climb $W_a$
at speed at most $1$ and stay in $(a, 1)$ for all $t \ge 0$, and $V > 0$.** Let $\rho > 0$,
$R_0 > 0$ and $R_1 > R_0 e^{-\rho}$, let $x_0 = (1 + \log(R_0/R_1)/\rho)/2$ with the natural
logarithm, let $0 \le a < x_0$ and $b = a + 1 - x_0$, let
$W_a(x) = \min(R_0 e^{\rho(|x - a| - a)}, R_1 e^{\rho(1 - x)})$ and
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$. Then:

1. $W_a$ increases strictly on $[a, b]$ and decreases strictly on $[b, 1]$;
2. for $x \in (a, b]$, the path $p(t) = \min(x + t, b)$ is $1$-Lipschitz, $t \mapsto W_a(p(t))$
   is nondecreasing on $[0, \infty)$, and $p(t) \in (a, b]$ for every $t \ge 0$;
3. for $x \in [b, 1)$, the path $p(t) = \max(x - t, b)$ is $1$-Lipschitz,
   $t \mapsto W_a(p(t))$ is nondecreasing on $[0, \infty)$, and $p(t) \in [b, 1)$ for every
   $t \ge 0$;
4. $V(x) > 0$ for every real $x$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for the use of such a
solution as a value function, which leads to a wrong control. The two explicit paths, the sets in
which they stay and the proof are derived here. -/
theorem zigzag_traps (hρ : 0 < ρ) (hR₀ : 0 < R₀) (h₁ : R₀ * exp (-ρ) < R₁) {a b : ℝ}
    (ha : 0 ≤ a) (hax : a < kinkPoint ρ R₀ R₁) (hb : b = a + 1 - kinkPoint ρ R₀ R₁) :
    StrictMonoOn (zigzag ρ R₀ R₁ a) (Icc a b) ∧ StrictAntiOn (zigzag ρ R₀ R₁ a) (Icc b 1) ∧
      (∀ x ∈ Ioc a b, LipschitzWith 1 (fun t => min (x + t) b) ∧
        MonotoneOn (fun t => zigzag ρ R₀ R₁ a (min (x + t) b)) (Ici 0) ∧
        ∀ t, 0 ≤ t → min (x + t) b ∈ Ioc a b) ∧
      (∀ x ∈ Ico b 1, LipschitzWith 1 (fun t => max (x - t) b) ∧
        MonotoneOn (fun t => zigzag ρ R₀ R₁ a (max (x - t) b)) (Ici 0) ∧
        ∀ t, 0 ≤ t → max (x - t) b ∈ Ico b 1) ∧
      ∀ x, 0 < exitValue ρ R₀ R₁ x := by
  obtain ⟨-, hab, hb1, -, -, -⟩ := zigzag_facts hρ hR₀ h₁ ha hax hb
  obtain ⟨-, p2, p3⟩ := zigzag_pieces hρ hR₀ h₁ ha hax hb
  have hmono : StrictMonoOn (zigzag ρ R₀ R₁ a) (Icc a b) := by
    intro x hx y hy hxy
    rw [p2 x hx, p2 y hy]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by nlinarith)) hR₀
  have hanti : StrictAntiOn (zigzag ρ R₀ R₁ a) (Icc b 1) := by
    intro x hx y hy hxy
    rw [p3 x hx.1, p3 y hy.1]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by nlinarith)) hR₀
  refine ⟨hmono, hanti, fun x hx => ⟨?_, ?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩,
    fun x => lt_max_of_lt_left (by positivity)⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), show x + s - (x + t) = s - t by ring]
  · intro s hs t ht hst
    exact hmono.monotoneOn ⟨le_min (by linarith [hx.1, hs.out]) hab.le, min_le_right _ _⟩
      ⟨le_min (by linarith [hx.1, ht.out]) hab.le, min_le_right _ _⟩
      (min_le_min_right _ (by linarith))
  · intro t ht
    exact ⟨lt_min (by linarith [hx.1]) hab, min_le_right _ _⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), show x - s - (x - t) = -(s - t) by ring,
      abs_neg]
  · intro s hs t ht hst
    exact hanti.antitoneOn ⟨le_max_right _ _, max_le (by linarith [hx.2, ht.out]) hb1.le⟩
      ⟨le_max_right _ _, max_le (by linarith [hx.2, hs.out]) hb1.le⟩
      (max_le_max_right _ (by linarith))
  · intro t ht
    exact ⟨le_max_right _ _, max_lt (by linarith [hx.2]) hb1⟩

/-! ### The grid -/

-- `V(y) = e^{-ρ h} max(V(y - h), V(y + h))` for `ρ, h ≥ 0` and nonnegative rewards.
private theorem exitValue_step (hρ : 0 ≤ ρ) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) {h : ℝ} (hh : 0 ≤ h)
    (y : ℝ) : exitValue ρ R₀ R₁ y =
      exp (-(ρ * h)) * max (exitValue ρ R₀ R₁ (y - h)) (exitValue ρ R₀ R₁ (y + h)) := by
  set A := R₀ * exp (-(ρ * y))
  set B := R₁ * exp (-(ρ * (1 - y)))
  set q := exp (ρ * h)
  have hq : 1 ≤ q := one_le_exp (mul_nonneg hρ hh)
  have hq0 : 0 < q := exp_pos _
  have hA : 0 ≤ A := mul_nonneg hR₀ (exp_pos _).le
  have hB : 0 ≤ B := mul_nonneg hR₁ (exp_pos _).le
  have e1 : exitValue ρ R₀ R₁ (y - h) = max (q * A) (B / q) := by
    unfold exitValue
    congr 1
    · rw [mul_left_comm, ← exp_add]; congr 2; ring
    · rw [div_eq_mul_inv, ← exp_neg, mul_assoc, ← exp_add]; congr 2; ring
  have e2 : exitValue ρ R₀ R₁ (y + h) = max (A / q) (q * B) := by
    unfold exitValue
    congr 1
    · rw [div_eq_mul_inv, ← exp_neg, mul_assoc, ← exp_add]; congr 2; ring
    · rw [mul_left_comm, ← exp_add]; congr 2; ring
  have h1 : B / q ≤ q * B := (div_le_self hB hq).trans (le_mul_of_one_le_left hB hq)
  have h2 : A / q ≤ q * A := (div_le_self hA hq).trans (le_mul_of_one_le_left hA hq)
  have hmax : max (max (q * A) (B / q)) (max (A / q) (q * B)) = q * max A B := by
    rw [mul_max_of_nonneg _ _ hq0.le]
    apply le_antisymm
    · exact max_le (max_le (le_max_left _ _) (h1.trans (le_max_right _ _)))
        (max_le (h2.trans (le_max_left _ _)) (le_max_right _ _))
    · exact max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
  rw [e1, e2, hmax, ← mul_assoc, ← exp_add, show -(ρ * h) + ρ * h = 0 by ring, exp_zero,
    one_mul]
  rfl

-- Two solutions of the scheme `v_k = g max(v_{k-1}, v_{k+1})` with `0 ≤ g < 1` and the same
-- end values agree on `{0, …, n}`: at a largest difference, the difference is at most `g`
-- times itself.
private theorem scheme_unique {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) {n : ℕ} {v w : ℕ → ℝ}
    (h0 : v 0 = w 0) (hn : v n = w n)
    (hv : ∀ k, 0 < k → k < n → v k = g * max (v (k - 1)) (v (k + 1)))
    (hw : ∀ k, 0 < k → k < n → w k = g * max (w (k - 1)) (w (k + 1))) :
    ∀ k ≤ n, v k = w k := by
  obtain ⟨m, hm, hmax⟩ :=
    (Finset.range (n + 1)).exists_max_image (fun k => |v k - w k|) ⟨0, by simp⟩
  have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  suffices hz : |v m - w m| = 0 by
    intro k hk
    have h := hmax k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have : |v k - w k| = 0 := le_antisymm (h.trans hz.le) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [h0]
  rcases hm'.lt_or_eq with hmn | rfl
  · have hk1 := hmax (m - 1) (Finset.mem_range.2 (by omega))
    have hk2 := hmax (m + 1) (Finset.mem_range.2 (by omega))
    have key : |v m - w m| ≤ g * |v m - w m| := by
      calc |v m - w m| = |g * max (v (m - 1)) (v (m + 1)) - g * max (w (m - 1)) (w (m + 1))| := by
            rw [← hv m hm0 hmn, ← hw m hm0 hmn]
        _ = g * |max (v (m - 1)) (v (m + 1)) - max (w (m - 1)) (w (m + 1))| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hg0]
        _ ≤ g * |v m - w m| :=
            mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans (max_le hk1 hk2)) hg0
    have := abs_nonneg (v m - w m)
    nlinarith
  · simp [hn]

/-- **For $\rho > 0$, $R_1 e^{-\rho} \le R_0$, $R_0 e^{-\rho} \le R_1$ and $n \ge 1$, the only
values $v_0, \dots, v_n$ with $v_0 = R_0$, $v_n = R_1$ and
$v_k = e^{-\rho/n} \max(v_{k-1}, v_{k+1})$ for $0 < k < n$ are $v_k = V(k/n)$.** Let $\rho > 0$
and $R_0$, $R_1$ be reals with $R_1 e^{-\rho} \le R_0$ and $R_0 e^{-\rho} \le R_1$, let
$V(x) = \max(R_0 e^{-\rho x}, R_1 e^{-\rho(1 - x)})$, let $n \ge 1$ and let
$(v_k)_{k \ge 0}$ be a real sequence. Then $v_0 = R_0$, $v_n = R_1$ and
$v_k = e^{-\rho/n} \max(v_{k-1}, v_{k+1})$ for every $0 < k < n$ hold if and only if
$v_k = V(k/n)$ for every $k \le n$.

Source: R. Munos, *A Study of Reinforcement Learning in the Continuous Case by the Means of
Viscosity Solutions*, Machine Learning 40, 2000 (not read; unverified), for a grid scheme for this
exit problem. The exact equivalence and the proof are derived here, except that the uniqueness also
follows from the uniqueness of the solution of the Bellman optimality equation for a Markov decision
process with finitely many states, a nonempty finite set of actions, real rewards and stochastic
transition probabilities and $0 \le \gamma < 1$, cited as (Puterman, *Markov Decision Processes*,
Wiley, 1994, Section 6.3; Bellman 1957) (not read; unverified), applied with $\gamma = e^{-\rho/n}$
to the process on the states $0, \dots, n$ with the actions left and right, in which a state $0 < k
< n$ gives the reward $0$ and moves to $k - 1$ or $k + 1$, and the states $0$ and $n$ stay where
they are with the rewards $(1 - \gamma) R_0$ and $(1 - \gamma) R_1$ (not formalized). -/
theorem grid_eq_exitValue_iff (hρ : 0 < ρ) (h₀ : R₁ * exp (-ρ) ≤ R₀)
    (h₁ : R₀ * exp (-ρ) ≤ R₁) {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ) :
    (v 0 = R₀ ∧ v n = R₁ ∧
      ∀ k, 0 < k → k < n → v k = exp (-(ρ / n)) * max (v (k - 1)) (v (k + 1))) ↔
      ∀ k ≤ n, v k = exitValue ρ R₀ R₁ (k / n) := by
  obtain ⟨hR₀, hR₁⟩ := nonneg_of_ends hρ h₀ h₁
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hw0 : exitValue ρ R₀ R₁ ((0 : ℕ) / n) = R₀ := by
    rw [Nat.cast_zero, zero_div, exitValue_zero h₀]
  have hwn : exitValue ρ R₀ R₁ ((n : ℕ) / n) = R₁ := by
    rw [div_self hn0, exitValue_one h₁]
  have hws : ∀ k, 0 < k → k < n → exitValue ρ R₀ R₁ (k / n) = exp (-(ρ / n)) *
      max (exitValue ρ R₀ R₁ ((k - 1 : ℕ) / n)) (exitValue ρ R₀ R₁ ((k + 1 : ℕ) / n)) := by
    intro k hk _
    have := exitValue_step hρ.le hR₀ hR₁ (h := 1 / n) (by positivity) (k / n)
    rw [mul_one_div] at this
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one, sub_div, add_div]
    exact this
  constructor
  · rintro ⟨hv0, hvn, hv⟩
    exact scheme_unique (exp_pos _).le (exp_lt_one_iff.2 (by
      have : 0 < ρ / n := div_pos hρ (by positivity)
      linarith)) (hv0.trans hw0.symm) (hvn.trans hwn.symm) hv hws
  · intro hv
    refine ⟨(hv 0 (Nat.zero_le _)).trans hw0, (hv n le_rfl).trans hwn, fun k hk hkn => ?_⟩
    rw [hv k hkn.le, hv (k - 1) (by omega), hv (k + 1) (by omega)]
    exact hws k hk hkn

end MathlibExt.Analysis.ViscositySolution
