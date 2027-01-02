/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.EffectiveDropletModel
import Mathlib.Tactic.NormNum

/-!
# Tests for the effective droplet model with first-order reactions
-/

namespace DomainsTest.Biology.Biochemistry.EffectiveDropletModel

open Domains.Biology.Biochemistry.EffectiveDropletModel

-- With `γ β = 1`, the volume fraction just outside a droplet of radius `2` is `1 / 2`.
example : interfaceVolumeFraction 1 1 2 = 1 / 2 := by
  norm_num [interfaceVolumeFraction]

-- A droplet of radius `1` with `γ β = 1` and `D_B = 1` exchanges no material with a background of
-- volume fraction `1`, and has outward flux `4 π` into a background without `B`.
example : outwardFlux 1 1 1 1 1 = 0 := by
  norm_num [outwardFlux, interfaceVolumeFraction]

example : outwardFlux 1 1 1 1 0 = 4 * Real.pi := by
  norm_num [outwardFlux, interfaceVolumeFraction]

-- The unit volume.
private noncomputable def unitVolume : {v : ℝ // 0 < v} := ⟨1, one_pos⟩

-- With every parameter equal to `1`, one droplet of radius `1` in a background of volume fraction
-- `1` shrinks at the rate `1 / 3`, and the background volume fraction decreases at the rate `1`.
example : (rates unitVolume 1 1 1 1 1 (fun _ : Fin 1 => 1) 1).1 0 = -(1 / 3) := by
  norm_num [rates]

example : (rates unitVolume 1 1 1 1 1 (fun _ : Fin 1 => 1) 1).2 = -1 := by
  norm_num [rates, outwardFlux, interfaceVolumeFraction, unitVolume]

-- Without droplets the background volume fraction follows the reactions alone.
example (Vs : {v : ℝ // 0 < v}) (DB γ β kf kb φ₀ : ℝ) :
    (rates Vs DB γ β kf kb (fun i : Fin 0 => i.elim0) φ₀).2 = kf * (1 - φ₀) - kb * φ₀ := by
  simp [rates]

end DomainsTest.Biology.Biochemistry.EffectiveDropletModel
