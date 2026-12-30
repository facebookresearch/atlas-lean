/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceMass

/-!
# A unit class modulo four and total mass
-/

open Filter MathlibExt.Combinatorics.PrimeWalk
open scoped Topology

example : Tendsto (fun X => ∑' n : ℕ, if (n : ZMod 4) = 1 then mass X 0 n else 0)
    atTop (𝓝 (1 / 2)) := by
  simpa [show (4 : ℕ).totient = 2 by decide] using tendsto_mass_class (q := 4) isUnit_one 0

example : Tendsto (fun X => ∑' n, mass X 1 n) atTop (𝓝 (1 / 2)) := by
  simpa [one_add_one_eq_two] using tendsto_mass 1
