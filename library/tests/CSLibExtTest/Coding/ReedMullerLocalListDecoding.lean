/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerLocalListDecoding
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tests for Reed–Muller list decoding with advice

The dimension-zero case admits an actual interpolation procedure, even though there are
no distinct points to chart. A linear interpolant tests a nonconstant Newton correction.
-/

namespace CSLibExtTest.Coding.ReedMullerLocalListDecoding

open Cslib.CodingTheory Cslib.CodingTheory.ReedMuller Polynomial Finset

example : ∃ interpolate : (ZMod 2 → ZMod 2) → (ZMod 2)[X][X],
    (∀ y, interpolate y ≠ 0 ∧ GuruswamiSudan.WeightedDegLE 1 1 (interpolate y) ∧
      ∀ t, GuruswamiSudan.HasRootMult (interpolate y) t (y t) 1) ∧
    ∃ z : Fin 0 → ZMod 2,
      (#{x : Fin 0 → ZMod 2 | localDecode 0 1 1 (fun _ => 0) interpolate (fun _ => 0)
        x z 0 ≠ some 0} : ℚ) ≤ 1 := by
  let F := ZMod 2
  have hq : Fintype.card F = 2 := ZMod.card 2
  have hm : Fintype.card F < ((range (1 + 1) ×ˢ range (1 + 1)).filter
      fun ij : ℕ × ℕ => ij.1 + 1 * ij.2 ≤ 1).card := by rw [hq]; decide
  have hi (y : F → F) : ∃ B : F[X][X], B ≠ 0 ∧ GuruswamiSudan.WeightedDegLE 1 1 B ∧
      ∀ t, GuruswamiSudan.HasRootMult B t (y t) 1 := by
    let e := (Fintype.equivFin F).symm
    obtain ⟨B, hB, hw, hr⟩ := GuruswamiSudan.exists_interpolant e (y ∘ e) 1 1 1
      (by simpa using hm)
    refine ⟨B, hB, hw, fun t => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective t
    exact hr i
  choose interpolate h using hi
  have H := localListDecodingAlongLines (F := F) 0 1 1 le_rfl (by rw [hq]; decide) hm
    (fun _ => 0) interpolate (fun x z hne => False.elim (hne (Subsingleton.elim x z))) h
  obtain ⟨z, hz⟩ := H.1 (fun _ => 0) 0 1 (by simp) (by simp) (by norm_num [hq])
  exact ⟨interpolate, h, z, by simpa [F] using hz⟩

example {F : Type*} [Field F] (t : F) :
    henselApprox (X - C (X : F[X])) t t 1 = taylor t X := by
  simp [henselApprox, Polynomial.map_sub, taylor_X, eval_sub, coeff_X]
  ring

end CSLibExtTest.Coding.ReedMullerLocalListDecoding
