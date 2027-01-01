/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PermutationDescendantCycleBudgets
import Mathlib.Tactic

/-! # Permutation-valued reports of two parent words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, words and substitution distance, pp. 132–134. Vadhan defines words and Hamming distance. The parental-choice protocol with a permutation output and its budget criterion are proved here. -/

open MathlibExt.InformationTheory.PermutationDescendantCycleBudgets
namespace PermutationDescendantCycleBudgetsTest
-- Choosing only one half of a transposition collapses the two reports.
example : ({true} : Finset Bool).piecewise (⇑(Equiv.swap true false)) (⇑(Equiv.refl Bool)) true=
    ({true} : Finset Bool).piecewise (⇑(Equiv.swap true false)) (⇑(Equiv.refl Bool)) false := by
  decide
-- So that switch set is not closed under the relative permutation.
example : ¬∀ i : Bool,i ∈ ({true} : Finset Bool) ↔
    ((Equiv.swap true false).trans (Equiv.refl Bool).symm) i ∈ ({true} : Finset Bool) := by
  intro h
  have bij := ((characterize (Equiv.refl Bool) (Equiv.swap true false) 0 0).1 {true}).2 h
  exact Bool.noConfusion (bij.1 (a₁ := true) (a₂ := false) (by decide))
end PermutationDescendantCycleBudgetsTest
