/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerViaReedSolomon
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Decoding a corrupted two-variable table over the ternary field -/

noncomputable section

namespace Cslib.CodingTheory.ReedMullerTests.ViaReedSolomon

open ReedMuller Polynomial Module

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev K := ZMod 3
private abbrev L := GaloisField 3 2
local instance : Fintype L := Fintype.ofFinite L
local instance : DecidableEq L := Classical.decEq L

-- Choose coordinates on the quadratic extension and swap them before presenting the input table.
private noncomputable def φ : L ≃ₗ[K] (Fin 2 → K) :=
  (finBasisOfFinrankEq K L (GaloisField.finrank 3 (by decide : 2 ≠ 0))).equivFun.trans
    (LinearEquiv.funCongrLeft K K (Equiv.swap 0 1))

private def received (x : Fin 2 → K) : K := if x = 0 ∨ x = 1 then x 0 + 1 else x 0
private noncomputable abbrev α := (Fintype.equivFin L).symm

-- The two corrupted entries have the all-zero and all-one addresses. For r=1, b=3 and N=9,
-- two errors are correctable; three would be exactly half the distance, not strictly below it.
example : hammingDist received (fun x : Fin 2 → K ↦ x 0) = 2 ∧
    ∃ P : L[X], P.natDegree ≤ 3 ∧ (∀ x : Fin 2 → K, P.eval (φ.symm x) = algebraMap K L (x 0)) ∧
      ReedSolomon.decode (ReedSolomon.KeySolver.ofChoice α 4 2)
        (fun i ↦ algebraMap K L (received (φ (α i)))) = some P := by
  have herr : hammingDist received (fun x : Fin 2 → K ↦ x 0) = 2 := by decide
  let f : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  obtain ⟨P, hdeg, _, hval, hdec⟩ := exists_rs_lift_decode (r := 1) φ f
    (by simp [f, MvPolynomial.totalDegree_X]) (by norm_num [K, ZMod.card])
  refine ⟨herr, P, ?_, ?_, ?_⟩
  · simpa [K, ZMod.card] using hdeg
  · intro x; simpa [f] using hval (φ.symm x)
  · have h := hdec α received 2 (by simpa [f] using herr.le) (by norm_num [K, ZMod.card])
    rw [show 1 * Fintype.card K ^ (2 - 1) + 1 = 4 by norm_num [K, ZMod.card]] at h
    exact h (ReedSolomon.KeySolver.ofChoice α 4 2)

end Cslib.CodingTheory.ReedMullerTests.ViaReedSolomon
