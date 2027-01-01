/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.KNormalCount
import Mathlib.FieldTheory.Finite.GaloisField

open Polynomial Module

private noncomputable abbrev orbitDim (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) := finrank K (Submodule.span K (Set.range fun i : ℕ => x ^ (Nat.card K ^ i)))

-- In characteristic two the degree-two Frobenius modulus is not square-free.
example : Nat.card {a : GaloisField 2 2 // orbitDim (ZMod 2) a + 1 = 2} =
    ∑ᶠ h : {h : (ZMod 2)[X] // h.Monic ∧ h ∣ X ^ 2 - 1 ∧ h.natDegree = 1},
      Nat.card (AdjoinRoot h.val)ˣ := by
  have hd := GaloisField.finrank 2 (n := 2) (by decide)
  have h := FiniteField.natCard_kNormal (ZMod 2) (GaloisField 2 2) 1 (by omega)
  dsimp only at h
  rw [hd] at h
  exact h

-- At k = n, check the formula by independently detecting zero from its orbit span.
example (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    (∑ᶠ h : {h : K[X] // h.Monic ∧ h ∣ X ^ finrank K L - 1 ∧ h.natDegree = 0},
      Nat.card (AdjoinRoot h.val)ˣ) = 1 := by
  classical
  have ht := FiniteField.natCard_kNormal K L (finrank K L) le_rfl
  dsimp only at ht
  rw [Nat.sub_self] at ht
  rw [← ht]
  have hz (a : L) : orbitDim K a + finrank K L = finrank K L ↔ a = 0 := by
    constructor
    · intro h
      have h₀ : orbitDim K a = 0 := by omega
      have hS := Submodule.finrank_eq_zero.mp h₀
      have ha : a ∈ Submodule.span K (Set.range fun i : ℕ => a ^ (Nat.card K ^ i)) :=
        Submodule.subset_span ⟨0, by simp⟩
      rwa [hS, Submodule.mem_bot] at ha
    · rintro rfl
      have hq : 0 < Nat.card K := Nat.card_pos
      simp [orbitDim, zero_pow (pow_ne_zero _ hq.ne')]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hz)]
  exact Nat.card_unique

-- Independent kernel enumeration in F₄ = F₂[t]/(t²+t+1). Squaring a+bt gives (a+b)+bt.
-- The two conjugates span dimension two iff their determinant is nonzero.
private def conjDet (x : Fin 2 → ZMod 2) : ZMod 2 := x 0 * x 1 - (x 0 + x 1) * x 1

example : (Finset.univ.filter fun x : Fin 2 → ZMod 2 => conjDet x ≠ 0).card = 2 := by decide
example : (Finset.univ.filter fun x : Fin 2 → ZMod 2 => conjDet x = 0 ∧ x ≠ 0).card = 1 := by
  decide
