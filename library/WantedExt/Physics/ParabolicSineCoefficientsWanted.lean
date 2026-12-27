/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Sine coefficients for a hinged unit beam -/

namespace BeamModes

/-- For each positive integer $n$, the coefficient of $\sin(n\pi x)$ for the deflection
$f(x) = x(x-1)/10$ on $[0,1]$, normalised as twice the integral of $f(x)\sin(n\pi x)$
over that interval, is zero for even $n$ and $-4/(5\pi^3 n^3)$ for odd $n$.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
(§5.2, Example 5.2.1, p. 284; §4.4.2, Theorem 4.4.1, p. 220;
§4.6, Example 4.6.1, p. 236)][lebl2026diffyqs] (not read; unverified). -/
public theorem_wanted sineCoeff_parabolicDeflection (n : ℕ+) :
    2 * (∫ x in (0 : ℝ)..1, x * (x - 1) / 10 * Real.sin ((n : ℝ) * Real.pi * x)) =
      if Even (n : ℕ) then 0 else -4 / (5 * Real.pi ^ 3 * (n : ℝ) ^ 3)

end BeamModes
