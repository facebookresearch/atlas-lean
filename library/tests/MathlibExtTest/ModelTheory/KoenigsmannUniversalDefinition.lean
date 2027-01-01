/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.KoenigsmannUniversalDefinition
import Mathlib.Data.Rat.Lemmas

/-! The same polynomial detects both even and odd prime denominators and excludes integers. -/

open MvPolynomial MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted

example : ∃ n : ℕ, 0 < n ∧ ∃ f : MvPolynomial (Fin 1 ⊕ Fin n) ℤ,
    (∃ x : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => (1 / 2 : ℚ)) x) f = 0) ∧
    (∃ x : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => (-1 / 17 : ℚ)) x) f = 0) ∧
    ∀ (z : ℤ) (x : Fin n → ℚ),
      eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => (z : ℚ)) x) f ≠ 0 := by
  obtain ⟨n, hn, f, hf⟩ := not_mem_range_intCast_iff_exists_eval_eq_zero_koenigsmann
  refine ⟨n, hn, f, (hf _).1 ?_, (hf _).1 ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hden := congrArg Rat.den hz
    norm_num at hden
  · rintro ⟨z, hz⟩
    have he := (eq_div_iff (by norm_num : (17 : ℚ) ≠ 0)).1 hz
    have hZ : z * 17 = -1 := by exact_mod_cast he
    omega
  · intro z x hx
    exact (hf _).2 ⟨x, hx⟩ ⟨z, rfl⟩
