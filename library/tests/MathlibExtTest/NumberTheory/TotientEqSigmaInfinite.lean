/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.BilinearSieve
import MathlibExt.NumberTheory.TotientEqSigmaInfinite.ZeroDensity

/-!
# Tests for the conventions of `zeroCount`, `lZeros` and `twists`
-/

namespace MathlibExt.NumberTheory.TotientEqSigmaInfinite.Tests

open Finset

/-- The count is `0` at modulus `0`, where `DirichletCharacter.LFunction` is not defined. -/
example (σ U : ℝ) : zeroCount 0 σ U = 0 := by
  simp [zeroCount]

/-- Both cutoffs of `lZeros` are inclusive: for `χ` of nonzero modulus, a zero `z` of `L(s, χ)` in
the critical strip belongs to the set for `σ = re z` and `U = |im z|`. -/
example {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1)
    (hz : χ.LFunction z = 0) : z ∈ lZeros χ z.re |z.im| :=
  ⟨le_rfl, h₀, h₁, le_rfl, hz⟩

/-- Each prime `r ≤ Q` contributes its `φ(r) - 1` nonprincipal characters. -/
private lemma card_twists (Q : ℕ) :
    (twists Q).card = ∑ r ∈ (range (Q + 1)).filter Nat.Prime, (r.totient - 1) := by
  classical
  rw [twists, card_sigma]
  refine sum_congr rfl fun r hr => ?_
  have : NeZero r := ⟨(mem_filter.mp hr).2.ne_zero⟩
  rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- The cutoff of `twists` is inclusive and principal characters are left out: the only character
modulo `2` is principal, and `Q = 3` brings in the one nonprincipal character modulo `3`. -/
example : (twists 2).card = 0 ∧ (twists 3).card = 1 := by
  simp only [card_twists]
  decide

end MathlibExt.NumberTheory.TotientEqSigmaInfinite.Tests
