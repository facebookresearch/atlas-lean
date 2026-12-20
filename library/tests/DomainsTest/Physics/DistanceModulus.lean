/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.DistanceModulus

/-!
# Tests for the distance modulus

For any source of positive luminosity `L` and any positive reference flux `F₀`, with the apparent
magnitude `-(5 / 2) * logb 10 (L / (4 * π * d ^ 2) / F₀)` at `d` parsecs:

* at 100 parsecs the magnitude exceeds the magnitude at 10 parsecs by five;
* at 2000 parsecs the magnitude exceeds the magnitude at 20 parsecs by ten, from the
  two-distance form;
* a distance modulus of ten puts the source at 1000 parsecs;
* a tenfold distance adds five magnitudes.
-/

open Real WantedExt.Physics

-- At 100 parsecs the magnitude is five more than at 10 parsecs.
example {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    -(5 / 2) * logb 10 (L / (4 * π * 100 ^ 2) / F₀) -
        -(5 / 2) * logb 10 (L / (4 * π * 10 ^ 2) / F₀) = 5 := by
  have h := (distance_modulus hL hF₀ 100 (by norm_num)).1
  norm_num at h ⊢
  linarith [h, logb_self_eq_one (b := 10) (by norm_num)]

-- At 2000 parsecs the magnitude is ten more than at 20 parsecs, a pair without the reference
-- distance.
example {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    -(5 / 2) * logb 10 (L / (4 * π * 2000 ^ 2) / F₀) -
        -(5 / 2) * logb 10 (L / (4 * π * 20 ^ 2) / F₀) = 10 := by
  rw [magnitude_sub_magnitude hL hF₀ (by norm_num) (by norm_num),
    show (2000 : ℝ) / 20 = 10 ^ 2 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
  norm_num

-- A distance modulus of ten puts the source at 1000 parsecs.
example {L F₀ d : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) (hd : 0 < d)
    (h : -(5 / 2) * logb 10 (L / (4 * π * d ^ 2) / F₀) -
        -(5 / 2) * logb 10 (L / (4 * π * 10 ^ 2) / F₀) = 10) :
    d = 1000 := by
  have h' := (distance_modulus hL hF₀ d hd).2.1
  simp only at h'
  rw [h] at h'
  norm_num at h'
  linarith

-- A tenfold distance adds five magnitudes.
example {L F₀ d : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) (hd : 0 < d) :
    -(5 / 2) * logb 10 (L / (4 * π * (10 * d) ^ 2) / F₀) =
      -(5 / 2) * logb 10 (L / (4 * π * d ^ 2) / F₀) + 5 :=
  (distance_modulus hL hF₀ d hd).2.2
