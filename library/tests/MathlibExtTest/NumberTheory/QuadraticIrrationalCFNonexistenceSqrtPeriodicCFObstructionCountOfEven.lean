/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfEven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.QuadraticIrrationalCFClassification

/-! # Tests for the obstruction count of even-length square-root continued fractions -/

namespace MathlibExtTest.NumberTheory
namespace QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfEven

open MetaMathlibExt

private noncomputable def obstructionCount (l : ℕ) : ℕ :=
  Set.ncard {v : Fin (l / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
    (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
    (∀ j : Fin (l / 2), (a (j.val + 1) : ZMod 2) = v j) ∧
    ∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a l (2 * b)}

private theorem count_six : obstructionCount 6 = 1 := by
  have h := sqrt_periodicCF_obstruction_count_of_even 6 (by decide) (by decide)
  change 3 * (obstructionCount 6 : ℤ) = 2 ^ (6 / 2 - 1) - (-1) ^ (6 / 2 - 1) at h
  norm_num at h
  exact_mod_cast (by linarith : (obstructionCount 6 : ℤ) = 1)

private theorem count_eight : obstructionCount 8 = 3 := by
  have h := sqrt_periodicCF_obstruction_count_of_even 8 (by decide) (by decide)
  change 3 * (obstructionCount 8 : ℤ) = 2 ^ (8 / 2 - 1) - (-1) ^ (8 / 2 - 1) at h
  norm_num at h
  exact_mod_cast (by linarith : (obstructionCount 8 : ℤ) = 3)

private theorem even_midpoint :
    ∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b (fun _ => 2) 6 (2 * b) := by
  apply (sqrt_hasPeriodicCF_exists_iff_of_even 6 (by decide) (by decide) _
    (fun _ _ _ => by decide) (fun _ _ _ => rfl)).mpr
  exact Or.inr (by decide)

private theorem odd_midpoint_odd_prefix :
    let a (i : ℕ) := if i = 1 ∨ i = 5 then 2 else 1
    ∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a 6 (2 * b) := by
  intro a
  have hp (i : ℕ) (_ : 1 ≤ i) (_ : i < 6) : 0 < a i := by
    dsimp [a]
    split <;> decide
  have hs (i : ℕ) (h1 : 1 ≤ i) (hi : i < 6) : a i = a (6 - i) := by
    have he : i = 1 ∨ i = 5 ↔ 6 - i = 1 ∨ 6 - i = 5 := by omega
    simp only [a, ← he]
  apply (sqrt_hasPeriodicCF_exists_iff_of_even 6 (by decide) (by decide) a hp hs).mpr
  decide

private theorem odd_midpoint_even_prefix :
    ¬∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b (fun _ => 1) 6 (2 * b) := by
  rw [sqrt_hasPeriodicCF_exists_iff_of_even 6 (by decide) (by decide) _
    (fun _ _ _ => by decide) (fun _ _ _ => rfl)]
  decide

end QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfEven
end MathlibExtTest.NumberTheory
