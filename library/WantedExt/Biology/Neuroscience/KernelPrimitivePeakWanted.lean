/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.AmariBump

/-!
# Peak of the primitive of a lateral-inhibition kernel

For a continuous, even, integrable kernel with `w > 0` on `[0, x₀)`, `w(x₀) = 0` and `w < 0`
on `(x₀, ∞)`, the positive zero `x₀` uniquely maximises the primitive on `(0, ∞)`.
-/

namespace WantedExt.Biology.Neuroscience.KernelPrimitivePeakWanted

open WantedExt.Biology.Neuroscience.AmariBumpWanted

/-- Let `w : ℝ → ℝ` be continuous, even and integrable. Suppose `x₀ > 0`, `w` is positive on
`[0, x₀)`, `w(x₀) = 0` and `w` is negative on `(x₀, ∞)`. Then the primitive `W(x) = ∫₀ˣ w(y) dy`
satisfies `W(x) < W(x₀)` for every `x > 0` distinct from `x₀`.

Source: [Z. P. Kilpatrick, *Ghosts of bump attractors in stochastic neural fields: bottlenecks
and extinction*, Discrete Contin. Dyn. Syst. Ser. B 21 (2016), 2211–2231 (Section 1,
pp. 2212–2213, conditions (i) and (ii), equation (4)) (not read; unverified)][kilpatrick2016ghosts].
Original result: [S. Amari, *Dynamics of pattern formation in lateral-inhibition type
neural fields*, Biol. Cybern. 27 (1977), 77–87 (not read; unverified)][amari1977dynamics]. -/
public theorem_wanted kernelPrimitive_lt_at_positive_zero {w : ℝ → ℝ} {x₀ : ℝ} :
    IsKernel w → 0 < x₀ → (∀ y, 0 ≤ y → y < x₀ → 0 < w y) → w x₀ = 0 →
    (∀ y, x₀ < y → w y < 0) → ∀ x > 0, x ≠ x₀ → kernelPrimitive w x < kernelPrimitive w x₀

end WantedExt.Biology.Neuroscience.KernelPrimitivePeakWanted
