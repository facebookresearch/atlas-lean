/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel

/-!
# Scale invariance tests for the two-dimensional Patlak–Keller–Segel system

These tests apply `parabolic_scaling_invariance` with sensitivity `1`, lifetime `1` and
dilation factor `2`: mass is preserved under doubling, and doubling maps solutions to
solutions on the rescaled interval `(0, 1/4)`.

Sources: E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation viewed as
an instability", Journal of Theoretical Biology 26(3) (1970), 399–415,
https://doi.org/10.1016/0022-5193(70)90092-5; J. Dolbeault and B. Perthame, "Optimal
critical mass in the two dimensional Keller–Segel model in ℝ²", Comptes Rendus
Mathématique 339(9) (2004), 611–616, Eqs. (1)–(2),
https://doi.org/10.1016/j.crma.2004.08.011.
-/

namespace DomainsTest.Biology.TwoDimensionalPatlakKellerSegel

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

example (u₀ : Plane → ℝ) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x) (hu₀_mem : MemLp u₀ 1 volume)
    (hM : 0 < mass u₀) (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution 1 u₀ 1 u v) :
    mass (rescaledInitial u₀ 2) = mass u₀ :=
  (parabolic_scaling_invariance 1 (by norm_num) u₀ hu₀_nonneg hu₀_mem hM 1 (by norm_num)
    u v hsol 2 (by norm_num)).1

example (u₀ : Plane → ℝ) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x) (hu₀_mem : MemLp u₀ 1 volume)
    (hM : 0 < mass u₀) (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution 1 u₀ 1 u v) :
    IsPKSSolution 1 (rescaledInitial u₀ 2) (1 / 4) (rescaledCell u 2)
      (fun x t => newtonPotential (fun y => rescaledCell u 2 y t) x) := by
  have h := (parabolic_scaling_invariance 1 (by norm_num) u₀ hu₀_nonneg hu₀_mem hM 1
    (by norm_num) u v hsol 2 (by norm_num)).2
  have e : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
  rwa [e] at h

end DomainsTest.Biology.TwoDimensionalPatlakKellerSegel
