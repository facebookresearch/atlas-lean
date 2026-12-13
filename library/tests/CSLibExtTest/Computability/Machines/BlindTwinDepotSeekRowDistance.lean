/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.BlindTwinDepotSeekRowDistance
public meta import CSLibExt.Computability.Machines.BlindTwinDepotSeekRowDistance

import Mathlib.Tactic
open DepotFit
-- The same two bills can hide either of two spacings on both signs of one radius.
example (x : ℚ) (h : x^2=4) : bill 1 0 x=bill 2 0 (x/2) := by
  unfold bill; congr 1 <;> nlinarith only [h]
-- With three different reference radii, zero corruptions cannot hide another calibration.
example (A B : ℚ) (alt : 0<A ∧ (A≠1 ∨ B≠0)) (y : Fin 3 → ℚ) :
    ¬∀ i : Fin 3,bill 1 0 i.val=bill A B (y i) := by
  intro h; obtain ⟨r,all⟩ := (shells (I:=Fin 3) 1 0 (by norm_num) (fun i => i.val)).1 A B alt y
  have l:=all 0 (h 0); have m:=all 1 (h 1); norm_num at l m; linarith
-- Equal unsigned offsets on a homogeneous network leave a gap/radius exchange even at fixed toll.
example (x : ℚ) (hx : x^2=9) : bill 2 5 x=bill 3 5 (2*x/3) := by
  apply Prod.ext <;> dsimp [bill] <;> nlinarith only [hx]
