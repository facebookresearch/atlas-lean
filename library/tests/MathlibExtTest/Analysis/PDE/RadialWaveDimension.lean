/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.RadialWaveDimension
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for raising the dimension of a radial wave

The profile `u(r, t) = r²` solves the radial wave equation in dimension `0` for every speed: both
sides vanish. The theorem then says that `v = u_r / r = 2` is of class `C²` and solves the
equation in dimension `2`.
-/

namespace MathlibExtTest.Analysis.PDE.RadialWaveDimension

open Set MathlibExt.Analysis.PDE.RadialWaveDimension

/-- `u(r, t) = r²` in dimension `0` gives a `C²` profile `v` solving the equation in dimension
`2`. -/
example (c : ℝ) :
    let v : ℝ → ℝ → ℝ := fun r t => deriv (fun s => (fun (s : ℝ) (_ : ℝ) => s ^ 2) s t) r / r
    ContDiffOn ℝ 2 (Function.uncurry v) (Ioi 0 ×ˢ univ) ∧
      ∀ r > 0, ∀ t ∈ (univ : Set ℝ),
        deriv (fun τ => deriv (fun τ' => v r τ') τ) t =
          c ^ 2 * (deriv (fun s => deriv (fun s' => v s' t) s) r +
            (((0 : ℕ) : ℝ) + 1) / r * deriv (fun s => v s t) r) := by
  refine radialWave_deriv_div isOpen_univ ?_ ?_
  · exact ((contDiff_fst.pow 2).contDiffOn : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => p.1 ^ 2) _)
  · intro r hr t _
    have hd : ∀ s : ℝ, deriv (fun s' : ℝ => s' ^ 2) s = 2 * s := fun s => by simp
    have hd2 : deriv (fun s : ℝ => 2 * s) r = 2 := by simp
    simp only [deriv_const', hd, hd2, Nat.cast_zero, zero_sub]
    field_simp
    ring

end MathlibExtTest.Analysis.PDE.RadialWaveDimension
