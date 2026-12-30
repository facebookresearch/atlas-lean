/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HellingerFDivergence

/-!
# Tests for the squared Hellinger distance as an f-divergence

* The f-divergence of a distribution from itself is `0`, through the identity and
  `hellingerDist_self`.
* Lumping along a map to a one-point type does not increase the distance.
* The mixture bound for a family of pairs indexed by `Bool`.
-/

namespace MathlibExtTest.InformationTheory.HellingerFDivergence

open MathlibExt.Probability.HellingerDistance MathlibExt.InformationTheory.FDivergence

-- The f-divergence of a distribution from itself is `0`, so its Hellinger distance is `0`.
example (P : PMF Bool) :
    fDiv (fun t => (√t - 1) ^ 2 / 2) (fun a => (P a).toReal) (fun a => (P a).toReal) = 0 := by
  rw [← hellingerDist_sq_eq_fDiv P P fun _ h => h, hellingerDist_self]
  norm_num

-- Lumping along a map to `Unit` does not increase the distance.
example (P Q : PMF Bool) (hQ : ∀ a, Q a ≠ 0) :
    hellingerDist (P.map fun _ => ()).toMeasure (Q.map fun _ => ()).toMeasure ≤
      hellingerDist P.toMeasure Q.toMeasure :=
  (hellingerDist_map_le_and_sq_bind_le (I := Unit)).1 P Q hQ fun _ => ()

-- The mixture bound for a family indexed by `Bool`.
example (π : PMF Bool) (P Q : Bool → PMF Bool) (hs : ∀ i, π i ≠ 0 → ∀ a, Q i a = 0 → P i a = 0) :
    hellingerDist (π.bind P).toMeasure (π.bind Q).toMeasure ^ 2 ≤
      ∑ i, (π i).toReal * hellingerDist (P i).toMeasure (Q i).toMeasure ^ 2 :=
  (hellingerDist_map_le_and_sq_bind_le (β := Unit)).2 π P Q hs

end MathlibExtTest.InformationTheory.HellingerFDivergence
