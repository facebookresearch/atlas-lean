/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Highest derivative test for interval Sobolev membership
-/

public section

namespace WantedExt.Analysis.IntervalSobolevHighestDerivativeWanted

open MeasureTheory
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Highest derivative test for interval Sobolev membership.** Let $m \ge 1$ be an integer,
$I$ a nonempty open real interval, bounded or unbounded, and $f \in L^2(I;\mathbb C)$.
Suppose $g_0$ represents $f$ almost everywhere on $I$ and, for each $0 \le j < m$, $g_j$ is
absolutely continuous on every compact subinterval of $I$ with derivative $g_{j+1}$ almost
everywhere on $I$. Teschl's criterion is that $f \in H^m(I)$ if and only if $g_m \in L^2(I)$,
without assuming square integrability of the intermediate derivatives. Here $H^m$ means
$W^{m,2}$ for both real and imaginary parts, identifying the real line with one-dimensional
Euclidean space by its sole coordinate.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS, 2014, §2.7,
(2.120)–(2.121), p. 95, and (2.123), p. 96)][teschl2014mathematical] (not read; unverified). -/
theorem_wanted memSobolevOn_iff_memLp_highestDeriv {m : ℕ} (hm : 1 ≤ m)
    {I : Set ℝ} (hopen : IsOpen I) (hint : I.OrdConnected) (hne : I.Nonempty)
    (f : Lp ℂ 2 (volume.restrict I)) (g : ℕ → ℝ → ℂ)
    (hzero : g 0 =ᵐ[volume.restrict I] f)
    (hac : ∀ j < m, ∀ a ∈ I, ∀ b ∈ I, AbsolutelyContinuousOnInterval (g j) a b)
    (hderiv : ∀ j < m, ∀ᵐ x ∂volume.restrict I, HasDerivAt (g j) (g (j + 1) x) x) :
    let U := {x : E 1 | x 0 ∈ I}
    (MemSobolevOn m 2 U (fun x => (f (x 0)).re) ∧
      MemSobolevOn m 2 U (fun x => (f (x 0)).im)) ↔ MemLp (g m) 2 (volume.restrict I)

end WantedExt.Analysis.IntervalSobolevHighestDerivativeWanted
