/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.LengthSeries
import Mathlib.InformationTheory.Coding.PrefixFree

open Cslib.Language InformationTheory PowerSeries RegularExpression
open scoped Computability

-- Distinct words of the same length both contribute to that coefficient.
example : lengthSeries (({[true]} : Language Bool) + {[false]}) = X + X := by
  have hd : Disjoint ({[true]} : Language Bool) {[false]} := by
    change Disjoint ({[true]} : Set (List Bool)) {[false]}
    simp
  rw [lengthSeries_add hd, lengthSeries_singleton, lengthSeries_singleton]
  simp

-- The two different cuts of a one-letter word rule out the product formula here.
example : ¬ UnambiguousProduct (1 + ({[()]} : Language Unit)) (1 + {[()]}) := by
  intro h
  have he : ([] : List Unit) ∈ 1 + ({[()]} : Language Unit) := Or.inl rfl
  have ha : [()] ∈ 1 + ({[()]} : Language Unit) := Or.inr rfl
  have heq := h (x₁ := ([], [()])) (x₂ := ([()], [])) ⟨he, ha⟩ ⟨ha, he⟩ rfl
  cases heq

-- One letter followed by any number of copies has a unique split and a geometric series.
example : lengthSeries (({[()]} : Language Unit) * ({[()]} : Language Unit)∗) =
    X * (1 - X)⁻¹ := by
  have hp : IsPrefixFree ({[()]} : Set (List Unit)) := by simp [IsPrefixFree]
  have hu : UnambiguousProduct ({[()]} : Language Unit) ({[()]} : Language Unit)∗ := by
    rintro ⟨u, v⟩ ⟨hu, _⟩ ⟨u', v'⟩ ⟨hu', _⟩ h
    change u = [()] at hu
    change u' = [()] at hu'
    subst u u'
    exact Prod.ext rfl (List.append_cancel_left h)
  have hd : IsUniquelyDecodable ({[()]} : Language Unit) := hp.isUniquelyDecodable (by simp)
  rw [lengthSeries_mul hu, lengthSeries_kstar hd, lengthSeries_singleton]
  simp

-- Even over the empty alphabet, the star of epsilon has multiple parses of epsilon.
example : ¬ IsUnambiguousRegex (star (1 : RegularExpression Empty)) := by
  intro h
  exact h.2.epsilon_notMem rfl

-- An empty factor masks the other factor's ambiguity.
example : IsUnambiguousRegex (0 * (char true + char true)) := Or.inl rfl

example : ¬ IsUnambiguousRegex (char true + char true) := by
  intro h
  have ht : [true] ∈ (char true).matches' := rfl
  exact Set.disjoint_left.mp h.2.2 ht ht

example : ∃ P Q : Polynomial ℚ, constantCoeff (Q : PowerSeries ℚ) = 1 ∧
    lengthSeries (star (char false)).matches' * (Q : PowerSeries ℚ) = P := by
  apply IsUnambiguousRegex.rational_lengthSeries
  have hp : IsPrefixFree ({[false]} : Set (List Bool)) := by simp [IsPrefixFree]
  exact ⟨trivial, hp.isUniquelyDecodable (by simp)⟩
