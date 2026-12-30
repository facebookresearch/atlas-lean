/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A logarithmic lower bound for the complete elliptic integral of the first kind -/

public section

namespace MathlibExt.Analysis.SpecialFunctions

/-- **A logarithmic lower bound for the complete elliptic integral of the first kind.** For a
real modulus $0 < k < 1$, put $k' = \sqrt{1 - k^2}$. The complete elliptic integral of the first
kind

$$K(k) = \int_0^{\pi/2} \frac{d\varphi}{\sqrt{1 - k^2 \sin^2 \varphi}}$$

satisfies

$$K(k) + \log k' \ge \log 4.$$

Here $\log$ is the natural logarithm.

Source: [NIST, *Digital Library of Mathematical Functions* (§19.2(ii), (19.2.4) and (19.2.8);
§19.9(i), (19.9.1)) (not read; unverified)][nistdlmf]. -/
public theorem_wanted log_four_le_completeEllipticK_add_log {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Real.log 4 ≤ (∫ φ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)) +
      Real.log (Real.sqrt (1 - k ^ 2))

end MathlibExt.Analysis.SpecialFunctions
