/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tail estimate for a straight segment of a Δ-contour
-/

@[expose] public section

open Filter

namespace WantedExt.Combinatorics

/-- For fixed real numbers `φ`, `c` and `E` with $0 < φ < π/2$ and $0 < E < 1/(4\cos φ)$,
the integral of $t^c (1 + t\cos φ/n)^{-n}$ from $(\log n)^2$ to $En$ is strictly less
than $n^{-2}$ for all sufficiently large natural numbers `n`.

Source: [P. Flajolet and A. Odlyzko, *Singularity Analysis of Generating Functions*
(SIAM J. Discrete Math. 3 (1990), §2, proof of Corollary 1, p. 224,
(2.22)–(2.23))][flajolet1990singularity]. -/
theorem_wanted rectilinearContourKernelTail (φ c E : ℝ) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2)
    (hE : 0 < E) (hE' : E < 1 / (4 * Real.cos φ)) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (Real.log n) ^ 2..E * n, t ^ c * (1 + t * Real.cos φ / n) ^ (-(n : ℤ))) <
        (n : ℝ) ^ (-2 : ℤ)

end WantedExt.Combinatorics
