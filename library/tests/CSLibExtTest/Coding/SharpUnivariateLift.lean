/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SharpUnivariateLift

/-! # Sharpness for a prescribed coordinate on the nine-element field -/

noncomputable section

namespace Cslib.CodingTheory.ReedMullerTests.SharpLift

open Polynomial Module ReedMuller

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev K := ZMod 3
private abbrev L := GaloisField 3 2
local instance : Fintype L := Fintype.ofFinite L

private def φ : L ≃ₗ[K] (Fin 2 → K) :=
  (finBasisOfFinrankEq K L (GaloisField.finrank 3 (by decide : 2 ≠ 0))).equivFun.trans
    (LinearEquiv.funCongrLeft K K (Equiv.swap 0 1))

-- The square of the specified coordinate has least ordinary degree six, not merely at most six.
example : ∃ P : L[X], P.degree = 6 ∧ (∀ z, P.eval z = algebraMap K L ((φ z 1) ^ 2)) ∧
    ¬ ∃ Q : L[X], Q.degree < 6 ∧ ∀ z, Q.eval z = algebraMap K L ((φ z 1) ^ 2) := by
  obtain ⟨_, P, hd, _, hv, hmin⟩ :=
    (sharp_coordinate_power_lift φ (r := 2) (by norm_num [K, ZMod.card])).2 1
  have hd' : P.degree = 6 := by simpa [K, ZMod.card] using hd
  have hv' (z : L) : P.eval z = algebraMap K L ((φ z 1) ^ 2) := by simpa using hv z
  refine ⟨P, hd', hv', ?_⟩
  rintro ⟨Q, hQ, hval⟩
  have h := (hmin Q (fun z ↦ (hval z).trans (hv' z).symm)).2
  exact hQ.not_ge (by simpa [K, ZMod.card] using h)

-- At r=0 the unique reduced representative is 1, including at a zero coordinate value.
example : ∃ P : L[X], P = 1 ∧ ∀ z, P.eval z = 1 := by
  obtain ⟨_, P, _, _, hv, huniq⟩ :=
    (sharp_coordinate_power_lift φ (r := 0) (by norm_num [K, ZMod.card])).2 0
  have h (z : L) : P.eval z = 1 := by simpa using hv z
  have hred : (1 : L[X]).natDegree < Fintype.card L := by simpa using (Fintype.card_pos (α := L))
  exact ⟨P, ((huniq 1 (fun z ↦ eval_one.trans (h z).symm)).1 hred).symm, h⟩

end Cslib.CodingTheory.ReedMullerTests.SharpLift
