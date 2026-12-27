/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationsWithLength.OrientedWordEquations

/-! # Tests for oriented word equations -/

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

-- Infinitely many variables remain unused in each example over `ℕ`.
private abbrev Eqn := WordEq Char ℕ
private abbrev Symbol := Char ⊕ ℕ
private def x : Symbol := .inr 0
private def y : Symbol := .inr 1
private def z : Symbol := .inr 2
private def a : Symbol := .inl 'a'
private def b : Symbol := .inl 'b'

example : (⟨[x, a, y, z, b], [x, a, y, b, z]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

example : (⟨[x, a], [x, y]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

example : ¬ (⟨[x, a, z, y, b], [x, a, y, b, z]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

example : ¬ (⟨[x, a, b, y], [y, b, a, x]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

-- The only shared variable is forced to be strictly between the other two.
example : (⟨[y, x], [x, z]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

example : (⟨[], [z, y, x]⟩ : Eqn).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

example : (⟨[], []⟩ : WordEq Empty Empty).IsOriented := by
  rw [← isRegularOrdered_iff_isOriented (by decide)]
  decide

-- Nondecreasing occurrences allow repetitions; regularity is needed for the converse.
example : (⟨[x, a, b, x], [y, b, a, y]⟩ : Eqn).IsOriented ∧
    ¬ (⟨[x, a, b, x], [y, b, a, y]⟩ : Eqn).IsRegularOrdered := by
  refine ⟨⟨inferInstance, ?_, ?_⟩, ?_⟩ <;> decide

end Cslib.AutomatedReasoning.StringConstraints.WordEq
