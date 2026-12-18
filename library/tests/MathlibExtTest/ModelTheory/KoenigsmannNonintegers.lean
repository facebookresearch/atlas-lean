/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.KoenigsmannNonintegers
import Mathlib.Data.Rat.Lemmas

/-!
# Testing the Diophantine definition of rational nonintegers
-/

open MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted MvPolynomial

-- One system accepts fractions with dyadic and odd denominators, but rejects every integer.
example : ∃ (n : ℕ) (P : Finset (MvPolynomial (Fin 1 ⊕ Fin n) ℤ)),
    let accepts := fun t : ℚ => ∃ y : Fin n → ℚ, ∀ f ∈ P,
      eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => t) y) f = 0
    accepts (1 / 2) ∧ accepts (-1 / 17) ∧ ∀ m : ℤ, ¬accepts m := by
  obtain ⟨n, P, h⟩ := isDiophantineSet_compl_range_intCast_koenigsmann
  refine ⟨n, P, (h (fun _ => 1 / 2)).mp ?_, (h (fun _ => -1 / 17)).mp ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hd := congrArg Rat.den hm
    simp [one_div] at hd
  · rintro ⟨m, hm⟩
    have hd := congrArg Rat.den hm
    simp [neg_div, one_div] at hd
  · intro m hm
    exact (h (fun _ => m)).mpr hm ⟨m, rfl⟩
