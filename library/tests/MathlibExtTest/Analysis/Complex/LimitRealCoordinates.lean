/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LimitRealCoordinates

/-!
# Tests for complex function limits in real coordinates

The identity, whose real part is the first coordinate, and the conjugation, whose punctured limit
follows from the limits of its real and imaginary parts.
-/

open Filter Topology Complex
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

-- For `f = id`, the punctured limit `a + ib` gives the limit of the real part `(x, y) ↦ x`.
example (a b : ℝ) :
    Tendsto (fun p : Rn 2 => ((p 0 : ℂ) + (p 1 : ℂ) * I).re) (𝓝[≠] !₂[a, b]) (𝓝 a) :=
  (tendsto_nhdsNE_iff_tendsto_re_im (f := id)).1
    (tendsto_id.mono_left nhdsWithin_le_nhds) |>.1

-- Conversely, the real and imaginary parts of `conj` tend to `a` and `-b`, so `conj z → a - ib`.
example (a b : ℝ) : Tendsto (fun z : ℂ => (starRingEnd ℂ) z) (𝓝[≠] ((a : ℂ) + b * I))
    (𝓝 ((a : ℂ) + ((-b : ℝ) : ℂ) * I)) := by
  have h0 : Continuous fun p : Rn 2 => p 0 := by fun_prop
  have h1 : Continuous fun p : Rn 2 => p 1 := by fun_prop
  refine tendsto_nhdsNE_iff_tendsto_re_im.2 ⟨?_, ?_⟩
  · simpa using (h0.tendsto !₂[a, b]).mono_left nhdsWithin_le_nhds
  · simpa using (h1.tendsto !₂[a, b]).mono_left nhdsWithin_le_nhds
