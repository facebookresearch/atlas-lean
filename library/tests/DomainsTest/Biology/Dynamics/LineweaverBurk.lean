/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LineweaverBurk

/-!
# Numerical instance of the Lineweaver–Burk double-reciprocal form

At `V = 2` and `KM = 3`, the Michaelis–Menten rate at substrate concentration `s = 1`
is positive with reciprocal `2 = 1 / 2 + (3 / 2) * 1`. Both directions of the
point-line correspondence hold: `(1, 2)` comes from `s = 1`, and `(2, 7 / 2)` comes
from `s = 1 / 2`. The line has slope `3 / 2`, vertical intercept `1 / 2` and horizontal
intercept `-1 / 3`, and each pair of slope and intercepts recovers `V = 2` and `KM = 3`.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equations 1 and 1c; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 4.2, Equation (10).
-/

namespace DomainsTest.Biology.LineweaverBurk

open MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.LineweaverBurk

example :
    (0 < mmRate (2 : ℝ) 3 1 ∧ 1 / mmRate 2 3 1 = 1 / 2 + 3 / 2 * (1 / (1 : ℝ))) ∧
    ((2 : ℝ) = 1 / 2 + 3 / 2 * (1 : ℝ)) ∧
    (∃ s : ℝ, 0 < s ∧ (2 : ℝ) = 1 / s ∧ (7 / 2 : ℝ) = 1 / mmRate 2 3 s) ∧
    ((1 / 2 + 3 / 2 * (2 : ℝ)) - (1 / 2 + 3 / 2 * (1 : ℝ)) = 3 / 2 * ((2 : ℝ) - 1)) ∧
    ((1 : ℝ) / 2 + 3 / 2 * (0 : ℝ) = 1 / 2) ∧
    (∀ x : ℝ, (1 : ℝ) / 2 + 3 / 2 * x = 0 → x = -1 / 3) ∧
    ((1 : ℝ) / 2 + 3 / 2 * (-1 / 3) = 0) ∧
    ((2 : ℝ) = 1 / (1 / 2) ∧ (3 : ℝ) = 3 / 2 / (1 / 2)) ∧
    ((2 : ℝ) = -1 / (3 / 2 * (-1 / 3)) ∧ (3 : ℝ) = -1 / (-1 / 3)) ∧
    ((2 : ℝ) = 1 / (1 / 2) ∧ (3 : ℝ) = -1 / (-1 / 3)) := by
  obtain ⟨hpos, hpts, hsal, hy, hx, hrec1, hrec2, hrec3⟩ :=
    lineweaverBurk (2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num)
  have h1 := (hpos 1 one_pos).2
  have harith : ((1 : ℝ) / 2 + 3 / 2 * (1 / (1 : ℝ))) = 2 := by norm_num
  have h2v : (2 : ℝ) = 1 / mmRate 2 3 1 := by
    rw [h1]
    exact harith.symm
  have hfwd := (hpts 1 2).mp ⟨1, one_pos, by norm_num, h2v⟩
  have hline : ((7 : ℝ) / 2) = 1 / 2 + 3 / 2 * (2 : ℝ) := by norm_num
  have hbwd := (hpts 2 (7 / 2)).mpr ⟨by norm_num, hline⟩
  exact ⟨hpos 1 one_pos, hfwd.2, hbwd, hsal 1 2, hy,
    fun x h => (hx x).mp h, (hx (-1 / 3)).mpr rfl, hrec1, hrec2, hrec3⟩

end DomainsTest.Biology.LineweaverBurk
