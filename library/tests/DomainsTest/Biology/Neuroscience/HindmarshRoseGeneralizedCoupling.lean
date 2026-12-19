/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.HindmarshRoseGeneralizedCoupling

open Matrix Domains.Biology.Neuroscience.HindmarshRoseModes

-- On the two-neuron unit edge every vertex has degree `1`, so the generalized Laplacian sends the
-- constant vector to `1 - q` at each vertex: a constant state is not annihilated unless `q = 1`.
example (q : ℝ) :
    generalizedLaplacian UnitEdge.network q *ᵥ (fun _ => 1) = fun _ => 1 - q := by
  rw [(generalizedLaplacian_spectrum UnitEdge.network q).2.2]
  funext i
  fin_cases i <;> simp [UnitEdge.network, Fin.sum_univ_two]

-- With `q = 1/2` the alternating profile is an eigenvector with eigenvalue `-3/2`.
example : generalizedLaplacian UnitEdge.network (1 / 2) *ᵥ ![1, -1] = (-3 / 2 : ℝ) • ![1, -1] := by
  funext i
  fin_cases i <;> norm_num [generalizedLaplacian, UnitEdge.network, mulVec, dotProduct,
    Fin.sum_univ_two, diagonal_apply]

-- In the two-neuron example `d₁ d₂ = 1/20 > 0`, and the constant coefficient is `-53/100` at
-- `Λ = -2`, so its negative set is a nonempty open interval and the vertex test detects it.
example :
    (coefficients UnitEdge.params UnitEdge.rest
      (-(-3 * UnitEdge.params.a * UnitEdge.params.r * UnitEdge.params.d₂ * UnitEdge.rest.x ^ 2 +
          2 * UnitEdge.params.b * UnitEdge.params.r * UnitEdge.params.d₂ * UnitEdge.rest.x -
          UnitEdge.params.r * UnitEdge.params.s * UnitEdge.params.d₂ -
          UnitEdge.params.r * UnitEdge.params.d₁) /
        (2 * (UnitEdge.params.r * UnitEdge.params.d₁ * UnitEdge.params.d₂)))).2.2 < 0 := by
  have hd : 0 < UnitEdge.params.d₁ * UnitEdge.params.d₂ := by norm_num [UnitEdge.params]
  have hC := ((coefficients_quadratic UnitEdge.params UnitEdge.rest).2.2 hd).2.2.2
  refine hC.mp ⟨-2, ?_⟩
  show (coefficients UnitEdge.params UnitEdge.rest (-2)).2.2 < 0
  norm_num [coefficients, voltageShift, recoveryShift, UnitEdge.params, UnitEdge.rest]

-- The linear coefficient of the two-neuron example is `Λ² / 20 - 63 Λ / 25 + 9 / 4`.
example (Λ : ℝ) :
    (coefficients UnitEdge.params UnitEdge.rest Λ).2.1 = Λ ^ 2 / 20 - 63 * Λ / 25 + 9 / 4 := by
  rw [(coefficients_quadratic UnitEdge.params UnitEdge.rest).1 Λ]
  norm_num [UnitEdge.params, UnitEdge.rest]
  ring
