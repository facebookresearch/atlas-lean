/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.AllometricMaturation
import Mathlib.Tactic.NormNum

/-!
# Tests for allometric size scaling with sigmoid maturation

The propofol model's clearance maturation, with $E_{50} = 42.3$ weeks and $\lambda = 9.06$, takes
the value $1/2$ at a postmenstrual age of $42.3$ weeks; with $\lambda = 1$ the maturation function
of weight with $E_{50} = 33.6$ is the $E_{\max}$ function $\mathrm{WGT}/(\mathrm{WGT} + 33.6)$; and
the clearance of the standard patient is $\theta\,g$.
-/

open MathlibExt.Biology.Dynamics.GoldbeterKoshland (hill)
open Domains.Biology.Biophysics.AllometricMaturation

namespace DomainsTest.Biology.Biophysics.AllometricMaturation

-- Propofol's clearance maturation is half complete at a postmenstrual age of 42.3 weeks.
example : hill 9.06 42.3 42.3 = 1 / 2 :=
  (hill_maturation_properties (by norm_num) (by norm_num)).2.1

-- With steepness 1, the maturation function of weight is the `E_max` function `w / (w + 33.6)`.
example (w : ℝ) : hill 1 33.6 w = w / (w + 33.6) := by
  rw [MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill, Real.rpow_one, Real.rpow_one, add_comm]

-- With propofol's maturation constants, the standard patient's clearance is `θ * g`.
example (θ g : ℝ) (x pmaRef : Set.Ioi (0 : ℝ)) :
    clearance θ x x ⟨pmaRef, le_of_lt pmaRef.2⟩ pmaRef ⟨42.3, by norm_num⟩ ⟨9.06, by norm_num⟩ g =
      θ * g :=
  (clearance_of_ref θ x x _ pmaRef _ _ g rfl rfl).1

end DomainsTest.Biology.Biophysics.AllometricMaturation
