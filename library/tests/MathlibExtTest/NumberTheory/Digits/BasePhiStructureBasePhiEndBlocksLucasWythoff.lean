/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiEndBlocksLucasWythoff

/-!
# Tests for the end blocks ending in `0` of base phi expansions

Concrete instances of `MetaMathlibExt.basePhi_end_blocks_lucasWythoff`: the end blocks `10` and
`0100`, whose occurrence sets are generalized Beatty sets `V(1, 2, γ)` and `V(3, 1, γ)`, and the
end block `00`, which `3`, the term of `V₀(1, 2, 0)` at `n = 1`, has.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiEndBlocksLucasWythoff

open MetaMathlibExt

open scoped goldenRatio

/-- The end block $10$: the numbers $N \ge 1$ whose expansion has the digits $1, 0$ at positions
$1, 0$ form a generalized Beatty set $V(L_1, L_0, \gamma) = V(1, 2, \gamma)$ with $\gamma \le 0$. -/
example : ∃ γ : ℤ, γ ≤ 0 ∧ ∀ N : ℕ, 1 ≤ N →
    (N ∈ basePhiOccurrences 1 [1, 0] ↔ (N : ℤ) ∈ beattySet 1 2 γ) := by
  have h := basePhi_end_blocks_lucasWythoff.1 [1, 0] (by simp) (by simp) (by simp) (by simp)
    (by simp)
  simpa [lucasNumber_one, lucasNumber_zero] using h

/-- The end block $0100$, which starts with $0$: the numbers $N \ge 1$ whose expansion has the
digits $0, 1, 0, 0$ at positions $3, 2, 1, 0$ form a generalized Beatty set
$V(L_2, L_1, \gamma) = V(3, 1, \gamma)$ with $\gamma \le 0$. -/
example : ∃ γ : ℤ, γ ≤ 0 ∧ ∀ N : ℕ, 1 ≤ N →
    (N ∈ basePhiOccurrences 3 [0, 1, 0, 0] ↔ (N : ℤ) ∈ beattySet 3 1 γ) := by
  have h := basePhi_end_blocks_lucasWythoff.1 [0, 1, 0, 0] (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have hL2 : lucasNumber 2 = 3 := rfl
  norm_num [hL2, lucasNumber_one] at h
  exact h

/-- The end block $00$ at $m = 1$: $3 = \lfloor \varphi \rfloor + 2$ is the term of
$V_0(L_1, L_0, 0) = V_0(1, 2, 0)$ at $n = 1$, so an expansion of $3$ has the digits $0, 0$ at
positions $1, 0$. -/
example : 3 ∈ basePhiOccurrences 1 [0, 0] := by
  have h := (basePhi_end_blocks_lucasWythoff.2 1 le_rfl 3 (by norm_num)).1
  have hfloor : ⌊φ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by
      push_cast
      linarith [Real.goldenRatio_lt_two]⟩
  have hmem : ((3 : ℕ) : ℤ) ∈ beattySet₀ (lucasNumber (2 * 1 - 1)) (lucasNumber (2 * 1 - 2)) 0 :=
    ⟨1, by simp [generalizedBeatty, hfloor, lucasNumber_one, lucasNumber_zero]⟩
  have h3 := h.mpr (Or.inr hmem)
  norm_num [List.replicate] at h3
  exact h3

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiEndBlocksLucasWythoff
