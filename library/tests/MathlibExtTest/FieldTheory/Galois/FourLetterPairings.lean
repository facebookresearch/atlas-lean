/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.FourLetterPairings
import Mathlib.Data.Fintype.Perm

namespace FourLetterPairingsTest

open Equiv Finset MathlibExt.FieldTheory

/-- The pairing $\{\{1, 2\}, \{3, 4\}\}$, encoded as `{{0, 1}, {2, 3}}`. -/
def p₁ : FourLetterPairing := ⟨{{0, 1}, {2, 3}}, by decide⟩

/-- The pairing $\{\{1, 3\}, \{2, 4\}\}$, encoded as `{{0, 2}, {1, 3}}`. -/
def p₂ : FourLetterPairing := ⟨{{0, 2}, {1, 3}}, by decide⟩

/-- The pairing $\{\{1, 4\}, \{2, 3\}\}$, encoded as `{{0, 3}, {1, 2}}`. -/
def p₃ : FourLetterPairing := ⟨{{0, 3}, {1, 2}}, by decide⟩

/-- Every pairing is one of the three above. -/
theorem eq_p₁_or_eq_p₂_or_eq_p₃ (p : FourLetterPairing) :
    p.1 = p₁.1 ∨ p.1 = p₂.1 ∨ p.1 = p₃.1 := by
  obtain ⟨s, hs, hb, hd⟩ := p
  change s = _ ∨ s = _ ∨ s = _
  obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hs
  have hdAB := hd A (by simp) B (by simp) hAB
  obtain ⟨a, a', haa, rfl⟩ := card_eq_two.mp (hb _ (mem_insert_self _ _))
  obtain ⟨b, b', hbb, rfl⟩ := card_eq_two.mp (hb _ (mem_insert_of_mem (mem_singleton_self _)))
  clear hb hd hs hAB
  revert a a' b b'
  decide

/-- Two overlapping blocks do not form a pairing. -/
example : ¬ (({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))).card = 2 ∧
    (∀ b ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))), b.card = 2) ∧
    ∀ b ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))),
      ∀ c ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 4))), b ≠ c → Disjoint b c) := by
  decide

/-- A single block does not form a pairing. -/
example : ¬ (({{0, 1}} : Finset (Finset (Fin 4))).card = 2) := by
  decide

/-- The instance action is `FourLetterPairing.act`. -/
example (σ : Perm (Fin 4)) (p : FourLetterPairing) : σ • p = FourLetterPairing.act σ p := rfl

/-- The transposition $(12)$ sends $\{\{1, 3\}, \{2, 4\}\}$ to $\{\{2, 3\}, \{1, 4\}\}$, so it
moves that pairing. -/
example : (FourLetterPairing.act (swap 0 1) p₂).1 = {{1, 2}, {0, 3}} ∧
    (FourLetterPairing.act (swap 0 1) p₂).1 ≠ p₂.1 := by
  decide

/-- The double transposition $(12)(34)$ fixes each of the three pairings. -/
example : FourLetterPairing.act (swap 0 1 * swap 2 3) p₁ = p₁ ∧
    FourLetterPairing.act (swap 0 1 * swap 2 3) p₂ = p₂ ∧
    FourLetterPairing.act (swap 0 1 * swap 2 3) p₃ = p₃ :=
  ⟨Subtype.ext (by decide), Subtype.ext (by decide), Subtype.ext (by decide)⟩

/-- $(12)(34)$ is in the kernel, read off from the theorem. -/
example : swap 0 1 * swap 2 3 ∈ (MulAction.toPermHom (Perm (Fin 4)) FourLetterPairing).ker := by
  rw [← SetLike.mem_coe, FourLetterPairing.ker_toPermHom]
  simp

/-- The transposition $(12)$ is not in the kernel. -/
example : swap 0 1 ∉ (MulAction.toPermHom (Perm (Fin 4)) FourLetterPairing).ker := by
  rw [← SetLike.mem_coe, FourLetterPairing.ker_toPermHom]
  decide

/-- The four permutations of the kernel are distinct. -/
example : ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
    Finset (Perm (Fin 4))).card = 4 := by
  decide

end FourLetterPairingsTest
