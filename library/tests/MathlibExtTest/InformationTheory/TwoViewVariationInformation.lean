/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TwoViewVariationInformation
import Mathlib.Tactic

open InformationTheory Finset

namespace TwoViewVariationInformationTest

-- Independently written channel, two-read kernel and joint-versus-product variation.
private noncomputable def K (d : ℝ) (x y : Bool) : ℝ := if x = y then 1 - d else d
private noncomputable def W (a b : ℝ) (x : Bool) (u : Bool × Bool) : ℝ := K a x u.1 * K b x u.2
private noncomputable def I {Y : Type} [Fintype Y] (T : Bool → Y → ℝ) : ℝ :=
  (∑ x : Bool, ∑ y, |T x y / 2 - (1 / 2) * ((T false y + T true y) / 2)|) / 2

private theorem pair (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    I (W a b) = max |1 / 2 - a| |1 / 2 - b| :=
  (two_view_variation_information a b ha hb).2.2.2

-- At crossover rates 1/4 and 1/2, the second read contributes no variation information.
example : I (W (1 / 4) (1 / 2)) = 1 / 4 := by
  rw [pair _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)]; norm_num

-- Equal crossovers `1/4`: the pair carries `1/4`. The reads are not independent in their
-- marginal law: `Pr(A = 0, B = 0) = 5/16`, not `1/4`.
example : I (W (1 / 4) (1 / 4)) = 1 / 4 := by
  rw [pair _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)]; norm_num [abs_of_pos]

example : (W (1 / 4) (1 / 4) false (false, false) + W (1 / 4) (1 / 4) true (false, false)) / 2 =
    5 / 16 := by
  norm_num [W, K]

-- A useful inversion beats a noisier read: `(1/3, 7/8)` gives `3/8`, from the second read.
example : I (W (1 / 3) (7 / 8)) = 3 / 8 := by
  rw [pair _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)]
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]; norm_num

-- Endpoints: pure noise on both reads gives `0`; a perfect read and a perfect inversion give `1/2`.
example : I (W (1 / 2) (1 / 2)) = 0 := by
  rw [pair _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)]; norm_num

example : I (W 0 1) = 1 / 2 := by
  rw [pair _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)]; norm_num

end TwoViewVariationInformationTest
