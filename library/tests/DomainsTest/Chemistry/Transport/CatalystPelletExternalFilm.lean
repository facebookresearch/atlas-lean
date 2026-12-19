/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Transport.CatalystPelletExternalFilm

/-!
# Tests of the external film resistance of a catalyst pellet

The instance `η = 1 / 2`, `k = 2`, `Sp = 6`, `Vp = 2`, `km = 1` has `Kf = 3`; its surface
concentration, observed rate constant `3 / 4` and reciprocal identity are checked. The rate-free
case `k = 0` gives a zero observed rate and a limit of zero, and the large-film limits are
exercised on the same instance.
-/

namespace DomainsTest.Chemistry.Transport.CatalystPelletExternalFilm

open _root_.Chemistry.Transport Filter
open scoped Topology

/-- With `Kf = 3`, `η * k = 1` and `cb = 4`, the balance has the solution `cs = 3`. -/
example (cs : ℝ) : (1 / 2 : ℝ) * 2 * cs = 3 * (4 - cs) ↔ cs = 3 := by
  have h := (catalystPellet_externalFilmResistance (k := 2) (cb := 4) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 cs
  rw [h]
  norm_num

/-- The same instance has observed rate constant `3 / 4`, with resistances `1` and `1 / 3`. -/
example : 1 / ((1 / 2 : ℝ) * 2 * 3 / ((1 / 2) * 2 + 3)) = 1 / ((1 / 2) * 2) + 1 / 3 :=
  (catalystPellet_externalFilmResistance (k := 2) (cb := 4) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num)

/-- As the film coefficient grows, the observed rate constant of the instance tends to `η * k`. -/
example : Tendsto (fun K : ℝ ↦ (1 / 2 : ℝ) * 2 * K / ((1 / 2) * 2 + K)) atTop
    (𝓝 ((1 / 2) * 2)) :=
  (catalystPellet_externalFilmResistance (k := 2) (cb := 4) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1

/-- With `k = 0` the observed rate vanishes, whatever the bulk concentration. -/
example (cb : ℝ) (hcb : 0 ≤ cb) : (1 / 2 : ℝ) * 0 * 3 / ((1 / 2) * 0 + 3) * cb = 0 :=
  (catalystPellet_externalFilmResistance (k := 0) (cb := cb) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) le_rfl hcb (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1 rfl

/-- With `k = 0` the surface concentration equals the bulk concentration. -/
example (cb cs : ℝ) (hcb : 0 ≤ cb) :
    (1 / 2 : ℝ) * 0 * cs = 3 * (cb - cs) ↔ cs = 3 * cb / ((1 / 2) * 0 + 3) :=
  (catalystPellet_externalFilmResistance (k := 0) (cb := cb) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) le_rfl hcb (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 cs

/-- The overall factor of the instance tends to `η = 1 / 2` as the film coefficient grows. -/
example : Tendsto (fun K : ℝ ↦ (1 / 2 : ℝ) * 2 * K / ((1 / 2) * 2 + K) / 2) atTop
    (𝓝 (1 / 2)) :=
  (catalystPellet_externalFilmResistance (k := 2) (cb := 4) (η := 1 / 2) (km := 1)
    (Sp := 6) (Vp := 2) (Kf := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 (by norm_num)

end DomainsTest.Chemistry.Transport.CatalystPelletExternalFilm
