/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle

namespace WantedExt.Analysis.OneSidedSumsWanted

open Set Filter Topology
open scoped Topology BigOperators

-- Piecewise smooth functions on an interval. A function $f : \mathbb{R} \to \mathbb{C}$ is
-- piecewise smooth on $[a, b]$ when there is a finite set $S$ of breakpoints with $a, b \in S$
-- such that $f$ is continuously differentiable on the punctured open interval $(a, b) \setminus S$
-- (hence on each open piece between consecutive breakpoints), and both $f$ and its derivative $f'$
-- have finite left and right limits at every breakpoint $x \in S$.
private def PiecewiseSmooth (f : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ s : Finset ℝ, a ∈ s ∧ b ∈ s ∧
    ContDiffOn ℝ 1 f (Ioo a b \ ↑s) ∧
    ∀ x ∈ (↑s : Set ℝ),
      (∃ lPlus lMinus : ℂ, Tendsto f (nhdsWithin x (Ioi x)) (𝓝 lPlus) ∧
        Tendsto f (nhdsWithin x (Iio x)) (𝓝 lMinus)) ∧
      (∃ lPlus lMinus : ℂ, Tendsto (deriv f) (nhdsWithin x (Ioi x)) (𝓝 lPlus) ∧
        Tendsto (deriv f) (nhdsWithin x (Iio x)) (𝓝 lMinus))

/-- **One-sided frequency sums at a jump.** Let $f : \mathbb{R} \to \mathbb{C}$ be $2\pi$-periodic
and piecewise smooth on a period, with Fourier coefficients
$c_n = \frac{1}{2\pi}\int_0^{2\pi} f(t) e^{-int}\,dt$ for $n \in \mathbb{Z}$. Consider the
positive and negative frequency sums at $x$,
$$\sum_{n=1}^{N} c_n e^{inx} \qquad\text{and}\qquad \sum_{n=1}^{N} c_{-n} e^{-inx}.$$
At a point $x$ of continuity of $f$, both sums converge as $N \to \infty$, and their limits add
up with $c_0$ to $f(x)$. At a genuine jump, where the one-sided limits $f(x^+)$ and $f(x^-)$
exist but differ, neither one-sided sum converges; however, adding the two sums at the same
cutoff $N$ and including $c_0$ converges to the average $(f(x^+) + f(x^-))/2$.

Sources:
- Victor Ivrii, *Partial Differential Equations*, §4.5.5, Remark 4.5.1(c), p. 163, (4.5.23),
  with coefficient convention (4.5.19), p. 162, and the piecewise regularity in
  Definition 4.4.1, p. 152
  (https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=173).
  Remark 4.5.1(c) states, without proof, convergence at points of continuity, failure at jump
  points, and the principal-value limit (4.5.23), and the non-convergence of each one-sided sum
  at a genuine jump follows from those statements.
-/
theorem_wanted one_sided_sums_at_jump (f : ℝ → ℂ)
    (hper : Function.Periodic f (2 * Real.pi))
    (hf : PiecewiseSmooth f 0 (2 * Real.pi)) :
    ∀ x : ℝ,
      (ContinuousAt f x →
        ∃ lPos lNeg : ℂ,
          Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) atTop (𝓝 lPos) ∧
          Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ),
              fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) atTop (𝓝 lNeg) ∧
          lPos + lNeg + fourierCoeffOn Real.two_pi_pos f 0 = f x) ∧
      (∀ lPlus lMinus : ℂ,
        Tendsto f (nhdsWithin x (Ioi x)) (𝓝 lPlus) →
        Tendsto f (nhdsWithin x (Iio x)) (𝓝 lMinus) →
        lPlus ≠ lMinus →
          (¬ ∃ l : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) atTop (𝓝 l)) ∧
          (¬ ∃ l : ℂ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ),
              fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) atTop (𝓝 l)) ∧
          Tendsto (fun N : ℕ ↦
              (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) +
              (∑ n ∈ Finset.Icc (-(N : ℤ)) (-1 : ℤ), fourierCoeffOn Real.two_pi_pos f n *
                Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) +
              fourierCoeffOn Real.two_pi_pos f 0)
            atTop (𝓝 ((lPlus + lMinus) / 2)))

end WantedExt.Analysis.OneSidedSumsWanted
