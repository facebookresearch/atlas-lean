/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SaturatedTreatmentSI

/-!
# Tests for the SI model with saturated treatment

The basic reproduction number at sample values, the treatment term's derivative at $0$, an endemic
equilibrium above the threshold, the disease-free equilibrium as a stable node, and the count of
endemic equilibria above the threshold and below it.
-/

namespace DomainsTest.Biology.Epidemiology.SaturatedTreatmentSI

open Domains.Biology.Epidemiology.SaturatedTreatmentSI
open MathlibExt.Biology.Dynamics.PlanarStability

-- `R₀ = βA/(d(δ + 1))` at `A = 3`, `d = β = b = 1`, `δ = 2` is `1`.
example : reproductionNumber ⟨1, 1, 2, 1, one_pos, one_pos, two_pos, one_pos⟩ 3 = 1 := by
  rw [reproductionNumber_eq]
  norm_num

-- The treatment term `bI/(I + b)` has derivative `1` at `I = 0`, here for `b = 1`.
example : HasDerivAt (fun I : ℝ => 1 * I / (I + 1)) 1 0 :=
  (reproductionNumber_eq_R0 ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩ (A := 1)
    zero_le_one).1

-- For `A = 4` and `d = β = δ = b = 1` the state `(4/3, 2)` is an endemic equilibrium.
example : field ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩ 4 ![4 / 3, 2] = 0 := by
  rw [field_eq_zero_iff _ _ (by norm_num)]
  norm_num [endemicPoly_eq, reproductionNumber_eq]

-- For `A = d = β = δ = b = 1`, `R₀ = 1/2` and the disease-free equilibrium `(1, 0)` is a stable
-- node.
example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -(1 * (1 / 1)); 0, 1 * (1 / 1) - 1 - 1]
    linearType J.trace J.det = .stableNode :=
  (linearization_diseaseFree ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩ 1).2.2.1
    (by rw [reproductionNumber_eq]; norm_num)

-- Above the threshold (`R₀ = 2`) there is exactly one endemic equilibrium.
example : (endemicSet ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩ 4).encard = 1 :=
  (endemic_count _ (by norm_num)).1 (by rw [reproductionNumber_eq]; norm_num)

-- Below the threshold (`R₀ = 19/20`), with `b = 1/10 < d/(β(δ + 1)) = 1/2`, there are two.
example :
    (endemicSet ⟨1, 1, 1, 1 / 10, one_pos, one_pos, one_pos, by norm_num⟩ (19 / 10)).encard = 2 :=
  (endemic_count _ (by norm_num)).2.2.2 (by rw [reproductionNumber_eq]; norm_num) (by norm_num)
    (by rw [reproductionNumber_eq, discrim]; norm_num)

end DomainsTest.Biology.Epidemiology.SaturatedTreatmentSI
