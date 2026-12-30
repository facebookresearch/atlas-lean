/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Analysis.SmoothPrimitivesSubMeanWanted

open MeasureTheory Filter Topology
open scoped ContDiff

/-- **Smooth primitives after subtracting the derivative mean.** Let $f$ be a real- or
complex-valued function (the source works over $\mathbb C$; real values are this
formalization's) absolutely continuous on $[0,\pi]$, with $f,f'\in L^2(0,\pi)$
and $f(0)=f(\pi)=0$, representing an element of $H^1_0(0,\pi)$. Let $g_n$ be smooth
on $[0,\pi]$ with $\|g_n-f'\|_2\to0$ as $n\to\infty$, and put
$h_n(t)=g_n(t)-\pi^{-1}\int_0^\pi g_n(y)\,dy$ and
$f_n(x)=\int_0^x h_n(t)\,dt$.
Then each $f_n$ is smooth on $[0,\pi]$, $f_n(0)=f_n(\pi)=0$, and
$\bigl(\|f_n-f\|_2^2+\|f'_n-f'\|_2^2\bigr)^{1/2}\to0$.

Source: Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*]
(https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91),
2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, converse approximation at the end
of part (ii) of the example, pp. 78–79, with (2.55); §2.7, (2.117)–(2.121), p. 95. -/
theorem_wanted smooth_primitives_sub_mean {𝕜 : Type*} [RCLike 𝕜]
    (f : ℝ → 𝕜) (g : ℕ → ℝ → 𝕜)
    (hf : AbsolutelyContinuousOnInterval f 0 Real.pi)
    (hfL2 : MemLp f 2 (volume.restrict (Set.Ioo 0 Real.pi)))
    (hfDerivL2 : MemLp (deriv f) 2 (volume.restrict (Set.Ioo 0 Real.pi)))
    (hf0 : f 0 = 0) (hfPi : f Real.pi = 0)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (Set.Icc 0 Real.pi))
    (happrox : Tendsto
      (fun n => lpNorm (g n - deriv f) 2 (volume.restrict (Set.Ioo 0 Real.pi)))
      atTop (𝓝 0)) :
    let μ := volume.restrict (Set.Ioo 0 Real.pi)
    let h : ℕ → ℝ → 𝕜 := fun n t =>
      g n t - Real.pi⁻¹ • (∫ y in (0 : ℝ)..Real.pi, g n y)
    let F : ℕ → ℝ → 𝕜 := fun n x => ∫ t in (0 : ℝ)..x, h n t
    (∀ n, ContDiffOn ℝ ∞ (F n) (Set.Icc 0 Real.pi)) ∧
    (∀ n, F n 0 = 0 ∧ F n Real.pi = 0) ∧
    Tendsto (fun n => Real.sqrt
      ((lpNorm (F n - f) 2 μ) ^ 2 + (lpNorm (deriv (F n) - deriv f) 2 μ) ^ 2))
      atTop (𝓝 0)

end WantedExt.Analysis.SmoothPrimitivesSubMeanWanted
