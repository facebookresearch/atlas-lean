/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchAlleeNonlinearDispersal

/-! Tests for `Domains.Biology.Ecology.TwoPatchAlleeNonlinearDispersal`, with `h = 1/2` and
`s = δ = 1`, so that `B = 1/2`.

* `e = 3/4`, `m = 7/60`: the points `(1/20, 21/40)` and `(7/12, 19/24)` are zeros of the field,
  and `equilibria_saddleNode` gives exactly two positive equilibria, as `m⋆ = 1/4`.
* `e = 3/4`, `m = 1/4`: the point `(1/4, 5/8)` is a zero of the field, where the Jacobian matrix
  has determinant `0` and trace `-11/8`.
* `e = 3/4`, `m = 1 > m⋆`: no positive equilibrium.
* `e = 1/4 < B`, `m = 1`: exactly one positive equilibrium.
* `e = B = 1/2`: exactly one positive equilibrium for `m = 1/2`, none for `m = 1 = 1 / (h + B)`.
* `e = 3/4`, `m = 1`: `(0, 1/2)` is locally exponentially stable; the type of the Jacobian matrix
  at `(0, 0)` is a saddle.
* `e = 1/4`: the type of the Jacobian matrix at `(0, 1/2)` is a saddle.
-/

open Set
open Domains.Biology.Ecology.TwoPatchAlleeNonlinearDispersal
open MathlibExt.Biology.Dynamics.PlanarStability MathlibExt.Analysis.ODE

namespace DomainsTest.Biology.Ecology.TwoPatchAlleeNonlinearDispersal

private lemma dispersalGain_one_one : dispersalGain 1 1 = 1 / 2 := by
  norm_num [dispersalGain]

private lemma sqrt_quarter : √(3 / 4 - dispersalGain 1 1) = 1 / 2 := by
  rw [dispersalGain_one_one, show (3 / 4 - 1 / 2 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- For `m = 7/60`, `e = 3/4`, `h = 1/2` and `s = δ = 1`, the points `(1/20, 21/40)` and
`(7/12, 19/24)` are zeros of `field`. -/
example : field (7 / 60) (3 / 4) (1 / 2) 1 1 ![1 / 20, 21 / 40] = 0 ∧
    field (7 / 60) (3 / 4) (1 / 2) 1 1 ![7 / 12, 19 / 24] = 0 := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [field, uDot, vDot]

/-- For `m = 7/60`, `e = 3/4`, `h = 1/2` and `s = δ = 1`, there are exactly two positive
equilibria. -/
example : (positiveEquilibria (7 / 60) (3 / 4) (1 / 2) 1 1).encard = 2 := by
  obtain ⟨-, -, -, -, h5, -⟩ := equilibria_saddleNode (e := 3 / 4) (h := 1 / 2) (δ := 1)
    (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨mstar, u₃, -, hm, -, -, ⟨z₁, z₂, hz, -, -⟩, -⟩ :=
    h5 (by rw [dispersalGain_one_one]; norm_num)
  rw [sqrt_quarter, dispersalGain_one_one] at hm
  obtain ⟨hset, hne, -, -⟩ := hz (7 / 60) (by norm_num) (by rw [hm]; norm_num)
  rw [hset, encard_pair hne]

/-- For `m = 1/4`, `e = 3/4`, `h = 1/2` and `s = δ = 1`, the point `(1/4, 5/8)` is a zero of
`field`, and `jacobian` there has determinant `0` and trace `-11/8`. -/
example : field (1 / 4) (3 / 4) (1 / 2) 1 1 ![1 / 4, 5 / 8] = 0 ∧
    (jacobian (1 / 4) (3 / 4) (1 / 2) 1 1 (1 / 4) (5 / 8)).det = 0 ∧
    (jacobian (1 / 4) (3 / 4) (1 / 2) 1 1 (1 / 4) (5 / 8)).trace = -11 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [field, uDot, vDot]
  · rw [jacobian, Matrix.det_fin_two_of]
    norm_num
  · rw [jacobian, Matrix.trace_fin_two_of]
    norm_num

/-- For `m = 1`, `e = 3/4`, `h = 1/2` and `s = δ = 1`, there is no positive equilibrium. -/
example : positiveEquilibria 1 (3 / 4) (1 / 2) 1 1 = ∅ := by
  obtain ⟨-, -, -, -, h5, -⟩ := equilibria_saddleNode (e := 3 / 4) (h := 1 / 2) (δ := 1)
    (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨mstar, u₃, -, hm, -, -, -, -, -, -, -, -, -, -, habove⟩ :=
    h5 (by rw [dispersalGain_one_one]; norm_num)
  rw [sqrt_quarter, dispersalGain_one_one] at hm
  exact habove 1 (by rw [hm]; norm_num)

/-- For `m = 1`, `e = 1/4`, `h = 1/2` and `s = δ = 1`, there is exactly one positive
equilibrium. -/
example : (positiveEquilibria 1 (1 / 4) (1 / 2) 1 1).encard = 1 := by
  obtain ⟨-, -, h3, -⟩ := equilibria_saddleNode (e := 1 / 4) (h := 1 / 2) (δ := 1) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h3 (by rw [dispersalGain_one_one]; norm_num) 1 one_pos

/-- For `e = 1/2`, `h = 1/2` and `s = δ = 1`, there is exactly one positive equilibrium for
`m = 1/2` and none for `m = 1`. -/
example : (positiveEquilibria (1 / 2) (1 / 2) (1 / 2) 1 1).encard = 1 ∧
    positiveEquilibria 1 (1 / 2) (1 / 2) 1 1 = ∅ := by
  obtain ⟨-, -, -, h4, -⟩ := equilibria_saddleNode (e := 1 / 2) (h := 1 / 2) (δ := 1)
    (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : (1 / 2 : ℝ) = dispersalGain 1 1 := dispersalGain_one_one.symm
  exact ⟨(h4 hB (1 / 2) (by norm_num)).1 (by rw [← hB]; norm_num),
    (h4 hB 1 one_pos).2 (by rw [← hB]; norm_num)⟩

/-- For `m = 1`, `e = 3/4`, `h = 1/2` and `s = δ = 1`, `(0, 1/2)` is locally exponentially
stable for `field`, and the type of `jacobian` at `(0, 0)` is `saddle`. -/
example : IsLocallyExponentiallyStable (field 1 (3 / 4) (1 / 2) 1 1) ![0, 1 / 2] ∧
    linearType (jacobian 1 (3 / 4) (1 / 2) 1 1 0 0).trace
      (jacobian 1 (3 / 4) (1 / 2) 1 1 0 0).det = .saddle := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := equilibria_saddleNode (e := 3 / 4) (h := 1 / 2)
    (δ := 1) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, h6 1⟩
  convert h7 1 one_pos (by rw [dispersalGain_one_one]; norm_num) using 2
  norm_num

/-- For `m = 1`, `e = 1/4`, `h = 1/2` and `s = δ = 1`, the type of `jacobian` at `(0, 1/2)` is
`saddle`. -/
example : linearType (jacobian 1 (1 / 4) (1 / 2) 1 1 0 (1 / 2)).trace
    (jacobian 1 (1 / 4) (1 / 2) 1 1 0 (1 / 2)).det = .saddle := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := equilibria_saddleNode (e := 1 / 4) (h := 1 / 2)
    (δ := 1) (s := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := h8 1 (by rw [dispersalGain_one_one]; norm_num)
  norm_num at this
  exact this

end DomainsTest.Biology.Ecology.TwoPatchAlleeNonlinearDispersal
