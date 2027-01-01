/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.QuadraticResponseHarmonics
import Mathlib.Tactic.NormNum

/-!
# Tests for the harmonics and combination tones of a quadratic response

With `a = b = A₁ = A₂ = 1`, `ω₁ = 1` and `ω₂ = 4`, the seven listed frequencies
`0, 1, 4, 2, 8, 5, 3` are distinct, the sum tone `(5, 1)` is a spectral line, and the response is
the cosine sum over the spectrum. The odd response `t ↦ cos t ^ 3` has vanishing sine Fourier
coefficients over `[0, 2π]`.
-/

namespace MathlibExtTest.Physics.QuadraticResponseHarmonics

open WantedExt.Physics

/-- The seven frequencies for `ω₁ = 1`, `ω₂ = 4` are distinct. -/
private theorem nodup_one_four :
    ((quadraticResponseLines 1 1 1 1 1 4).map Prod.fst).Nodup := by
  norm_num [quadraticResponseLines, abs_of_neg]

/-- The sum tone `ω₁ + ω₂ = 5` with coefficient `b A₁ A₂ = 1` is a spectral line. -/
example : ((5 : ℝ), (1 : ℝ)) ∈ quadraticResponseSpectrum 1 1 1 1 1 4 := by
  simp [quadraticResponseSpectrum, quadraticResponseLines]
  norm_num

/-- The response `x + x ^ 2` to `cos t + cos (4 t)` is the cosine sum over its spectrum. -/
example (t : ℝ) :
    1 * (1 * Real.cos (1 * t) + 1 * Real.cos (4 * t)) +
        1 * (1 * Real.cos (1 * t) + 1 * Real.cos (4 * t)) ^ 2 =
      ∑ p ∈ quadraticResponseSpectrum 1 1 1 1 1 4, p.2 * Real.cos (p.1 * t) := by
  obtain ⟨-, h, -, -⟩ := quadraticResponse_harmonics 1 1 1 1 1 4
  exact (h one_pos (by norm_num) nodup_one_four).2.2.1 t

/-- The odd response `t ↦ cos t ^ 3` has vanishing sine coefficients over `[0, 2π]`. -/
example (n : ℕ) :
    ∫ t in 0..2 * Real.pi / 1, (1 * Real.cos (1 * t)) ^ 3 * Real.sin ((n : ℝ) * 1 * t) = 0 := by
  obtain ⟨-, -, -, h⟩ := quadraticResponse_harmonics 0 0 0 0 0 0
  exact (h (fun u => u ^ 3) 1 1 (continuous_pow 3) (fun u => by ring) one_pos).2.2.2.2 n

end MathlibExtTest.Physics.QuadraticResponseHarmonics
