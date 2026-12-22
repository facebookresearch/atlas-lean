/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.Chudnovsky
import MathlibExt.Analysis.Ramanujan.Chudnovsky.Series
import MathlibExt.Analysis.Ramanujan.Chudnovsky.Schwarzian
import MathlibExt.Analysis.Ramanujan.Chudnovsky.KleinJ
import MathlibExt.Analysis.Ramanujan.Chudnovsky.Weber
import MathlibExt.Analysis.Ramanujan.Chudnovsky.WeberSchwarzian

namespace MathlibExtTest.Analysis.Ramanujan.Chudnovsky

open MathlibExt.Analysis.Ramanujan.Chudnovsky

-- The first coefficients of the Chudnovsky series: `(6n)!/((3n)! (n!)^3)`.
example : chudnovskyCoeff 0 = 1 := by decide
example : chudnovskyCoeff 1 = 120 := by decide
example : chudnovskyCoeff 2 = 83160 := by decide

-- The Schwarzian derivative of an affine map vanishes.
example (z : ℂ) : schwarzian (fun w => 2 * w + 3) z = 0 := by
  simp [schwarzian]

-- Klein's invariant is invariant under `z ↦ z + 1`.
example {z : ℂ} (hz : 0 < z.im) : kleinJ (z + 1) = kleinJ z := by
  simpa using kleinJ_moebius 1 1 0 1 (by norm_num) hz

-- Klein's invariant agrees with `WLight.jFunction` on the upper half-plane.
example (τ : UpperHalfPlane) : kleinJ τ = WLight.jFunction τ := kleinJ_eq_jFunction τ

-- Weber's identity `j = (𝔣²⁴ - 16)³ / 𝔣²⁴`.
example {z : ℂ} (hz : 0 < z.im) :
    kleinJ z = (weberF z ^ 24 - 16) ^ 3 / weberF z ^ 24 := by
  rw [kleinJ_eq_weberR hz, weberR, ← pow_mul]

-- A client can use Chudnovsky's formula in either form.
example : chudnovskySum = 1 / Real.pi := by
  rw [one_div]
  exact MathlibExt.Analysis.ChudnovskyWanted.Analysis.chudnovsky_formula_for_pi_inv

example : chudnovskySum ≠ Real.pi⁻¹ + 1 := by
  rw [MathlibExt.Analysis.ChudnovskyWanted.Analysis.chudnovsky_formula_for_pi_inv]
  exact (lt_add_one Real.pi⁻¹).ne

end MathlibExtTest.Analysis.Ramanujan.Chudnovsky
