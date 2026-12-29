/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ConstantWeightListObstruction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Constant-weight obstructions over two and three symbols

Binary common ones can be used by all words. Ternary common nonzeros need not agree, so the
certificate must allocate positions rather than assuming identical labels.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace ConstantWeightListObstructionTest

open MathlibExt.Combinatorics.Coding.ConstantWeightListObstruction Finset

private abbrev ternary := Fin 3
private def pair : Finset (Fin 2 → ternary) := {![1, 1], ![2, 2]}

-- The shared support has size two but the labels differ in both slots. The mixed center works.
example : (shared pair).card = 2 ∧ ∀ x ∈ pair, hammingDist (![1, 2] : Fin 2 → ternary) x = 1 := by
  decide +kernel

-- With just one shared nonzero, the binary shortcut would be wrong: these words differ in all
-- three positions, and no radius-one ternary ball can contain both.
example : let T : Finset (Fin 3 → ternary) := {![1, 1, 0], ![0, 2, 2]}
    (∀ x ∈ T, hammingNorm x = 2) ∧ (shared T).card = 1 ∧
      ¬∃ y, ∀ x ∈ T, hammingDist y x ≤ 1 := by decide +kernel

/-- **A binary constant-weight layer.**
The length-six binary words of weight four form a code of size fifteen. The distinct-subset
estimate forces two of these words to have at least three common ones.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.19(1), p. 157. The exercise asks for a general
obstruction, not this layer count. Here the binary weight-four layer of length six has fifteen
words and supplies a pair with at least three shared ones. -/
theorem weight_four : let C := univ.filter (fun x : Fin 6 → Fin 2 ↦ hammingNorm x = 4)
    C.card = 15 ∧ ∃ T ∈ C.powersetCard 2, 3 ≤ (shared T).card := by
  intro C
  have hc : C.card = 15 := by decide +kernel
  obtain ⟨T, hT, hs⟩ := large_shared C (fun x hx ↦ (mem_filter.mp hx).2)
    (by decide) (by decide : 0 < 2) (by omega)
  rw [hc] at hs
  norm_num at hs
  refine ⟨hc, T, hT, ?_⟩
  by_contra! h
  have hle : ((shared T).card : ℝ) ≤ 2 := by exact_mod_cast (show (shared T).card ≤ 2 by omega)
  linarith

end ConstantWeightListObstructionTest
