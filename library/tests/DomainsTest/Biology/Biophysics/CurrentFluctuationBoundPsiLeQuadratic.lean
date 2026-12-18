/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic
import Mathlib.Tactic.NormNum

/-!
# Tests for the per-edge quadratic bound

The examples in `DomainsTest.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic` apply
`Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic.psi_le_quadratic` to positive and
negative reference currents, with currents of both signs and positive non-unit traffic.

Sources: T. R. Gingrich, J. M. Horowitz, N. Perunov and J. L. England, "Dissipation bounds all
steady-state current fluctuations", Phys. Rev. Lett. 116 (2016) 120601, Eq. (12)
(with Ψ from Eqs. (9)–(10)) (arXiv:1512.02212).
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic

open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
open Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic

example : psi 3 2 3 ≤ Real.arsinh (2 / 3) / 4 := by
  have h := psi_le_quadratic 3 2 3 (by norm_num) (by norm_num)
  convert h using 1; norm_num; ring

example : psi (-3) (-2) 3 ≤ Real.arsinh (2 / 3) / 4 := by
  have h := psi_le_quadratic (-3) (-2) 3 (by norm_num) (by norm_num)
  rw [neg_div, Real.arsinh_neg] at h
  convert h using 1; norm_num; ring

example : psi (-1) 2 2 ≤ 9 / 4 * Real.arsinh 1 := by
  have h := psi_le_quadratic (-1) 2 2 (by norm_num) (by norm_num)
  convert h using 1; norm_num; ring

example : psi 1 (-2) 2 ≤ 9 / 4 * Real.arsinh 1 := by
  have h := psi_le_quadratic 1 (-2) 2 (by norm_num) (by norm_num)
  rw [neg_div, Real.arsinh_neg] at h
  convert h using 1; norm_num; ring

end DomainsTest.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic
