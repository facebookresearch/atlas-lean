/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.DistributionalSetSeparator
import Mathlib.Algebra.BigOperators.Ring.Finset

open MathlibExt.InformationTheory

namespace MathlibExt.InformationTheory.SetSeparatorCode

#print axioms omega_length
#print axioms length_bound
#print axioms count_choices
#print axioms exists_indices
#print axioms exists_prefixFree_expected_length_le

-- With all mass on the empty pair, the length bound there is independent of the universe.
-- The same decoder must still work on every other pair.
example (U : Type*) [Fintype U] :
    ∃ c : SetSeparatorCode U, c.IsPrefixFree ∧ (c.enc ⟨(∅, ∅), by simp⟩).length ≤ 7 ∧
      ∀ p, IsSeparatingSet (↑p.val.1) (↑p.val.2) {x | c.sep (c.enc p) x = true} := by
  classical
  let z : {p : Finset U × Finset U // Disjoint p.1 p.2} := ⟨(∅, ∅), by simp⟩
  obtain ⟨c, hp, h⟩ := exists_prefixFree_expected_length_le (U := U)
    (fun p => if p = z then 1 else 0) (by intro p; split <;> simp) (by simp)
  refine ⟨c, hp, ?_, c.correct⟩
  simp [ite_mul, z] at h
  exact_mod_cast h

end MathlibExt.InformationTheory.SetSeparatorCode
