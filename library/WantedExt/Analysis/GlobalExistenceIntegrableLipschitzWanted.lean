/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

@[expose] public section

namespace WantedExt.Analysis.GlobalExistenceIntegrableLipschitzWanted

open MeasureTheory Set
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

/-- **Spatial Lipschitz rate on the entire state space.** For a time-dependent vector field
$f$ on $\mathbb{R}\times\mathbb{R}^n$, its nonnegative extended-real spatial Lipschitz rate is
$L_f(t)=\sup_{u,v\in\mathbb{R}^n,\ u\ne v}
\|f(t,u)-f(t,v)\|/\|u-v\|$, with value $+\infty$ when these quotients are unbounded.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate
Studies in Mathematics 140 (2012), author's preliminary version, §2.3, equation (2.32), p. 41.
-/
private noncomputable def spatialLipschitzRate (n : ℕ) (f : ℝ × Rn n → Rn n) (t : ℝ) : ENNReal :=
  ⨆ (u : Rn n) (v : Rn n) (_ : u ≠ v),
    ENNReal.ofReal (‖f (t, u) - f (t, v)‖ / ‖u - v‖)

/-- **Global existence with a time-integrable spatial Lipschitz rate.** Let $n\ge1$ and let
$J$ be either $[t_0,T]$, where $t_0<T$, or $\mathbb{R}$. Let $U$ be an open subset of
$\mathbb{R}\times\mathbb{R}^n$ containing $J\times\mathbb{R}^n$, and let
$f:U\to\mathbb{R}^n$ be continuous and locally Lipschitz in the state variable at each time.
Write $L_f$ for the spatial Lipschitz rate over the entire state space.
For $J=[t_0,T]$, assume $\int_{t_0}^T L_f(t)\,dt<\infty$.
For $J=\mathbb{R}$, assume $\int_{-R}^R L_f(t)\,dt<\infty$ for every $R>0$.

Then, for every initial state $x_0\in\mathbb{R}^n$, there is a unique classical solution
$x:J\to\mathbb{R}^n$ of $x'(t)=f(t,x(t))$, $x(t_0)=x_0$.
The solution is $C^1$ on $J$, with right derivative at $t_0$ and left derivative at $T$
when $J=[t_0,T]$. For $J=\mathbb{R}$ the initial time $t_0$ is arbitrary.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate
Studies in Mathematics 140 (2012), author's preliminary version, §2.3, Corollary 2.6 and
equation (2.32), p. 41; Theorems 2.4–2.5 and the Picard-iterate estimate (2.29), pp. 39–41.
-/
theorem_wanted exists_unique_solution_of_lintegral_spatialLipschitzRate_lt_top
    (n : ℕ) (hn : 1 ≤ n) (t₀ : ℝ) (x₀ : Rn n)
    (J : Set ℝ) (U : Set (ℝ × Rn n)) (f : ℝ × Rn n → Rn n)
    (hU : IsOpen U) (hslab : J ×ˢ (univ : Set (Rn n)) ⊆ U)
    (hf : ContinuousOn f U)
    (hLip : ∀ t : ℝ, LocallyLipschitzOn {u : Rn n | (t, u) ∈ U} (fun u => f (t, u)))
    (hJ :
      (∃ T : ℝ, t₀ < T ∧ J = Icc t₀ T ∧
        (∫⁻ t in J, spatialLipschitzRate n f t) < ⊤) ∨
      (J = univ ∧ ∀ R : ℝ, 0 < R →
        (∫⁻ t in Icc (-R) R, spatialLipschitzRate n f t) < ⊤)) :
    ∃ x : ℝ → Rn n,
      ContDiffOn ℝ 1 x J ∧ x t₀ = x₀ ∧
      IsIntegralCurveOn x (fun t u => f (t, u)) J ∧
      ∀ y : ℝ → Rn n, ContinuousOn y J → y t₀ = x₀ →
        IsIntegralCurveOn y (fun t u => f (t, u)) J → EqOn y x J

end WantedExt.Analysis.GlobalExistenceIntegrableLipschitzWanted
