/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaximinShareNonexistenceGeneral
import MathlibExt.GameTheory.FairDivision.MaximinShareNonexistence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for maximin share counterexamples

At three agents, no two agents other than a designated one can share a valuation in the
counterexample. At four, every allocation leaves an agent with positive maximin share short.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible

example : ∃ m ≤ 13, ∃ v : Fin 3 → Fin m → ℝ,
    (∀ i g, 0 ≤ v i g) ∧ ∀ a, ¬∀ i j, i ≠ a → j ≠ a → v i = v j := by
  obtain ⟨m, hm, v, hv, h⟩ := exists_no_maximinShare_allocation 3 le_rfl
  refine ⟨m, hm, v, hv, fun a ha => ?_⟩
  obtain ⟨A, hA⟩ := (exists_maximinShare_allocation_of_shared_valuation v).1 ⟨a, ha⟩
  obtain ⟨i, hi⟩ := h A
  exact hi.not_ge (hA i)

example : ∃ m ≤ 16, ∃ v : Fin 4 → Fin m → ℝ, ∀ A : Fin m → Fin 4,
    ∃ i, 0 < maximinShare v i ∧ value v A i < maximinShare v i := by
  obtain ⟨m, hm, v, hv, h⟩ := exists_no_maximinShare_allocation 4 (by decide)
  refine ⟨m, hm, v, fun A => ?_⟩
  obtain ⟨i, hi⟩ := h A
  have hval : 0 ≤ value v A i := by
    rw [value, bundleValue]
    exact Finset.sum_nonneg fun g _ => hv i g
  exact ⟨i, hval.trans_lt hi, hi⟩

end MathlibExt.GameTheory.FairDivision.Indivisible
