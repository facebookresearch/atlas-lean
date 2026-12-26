/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.FiniteContractionCriterion
import Mathlib.Tactic

noncomputable section

open Set Topology ContinuousMap CWContraction
open RelCWComplex

-- Failure of contractibility is witnessed by one finite K that survives *every* finite
-- enlargement. It need not survive merely as a nonzero class in some chosen homology group.
example {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (bad : ¬ContractibleSpace C) : ∃ K : Subcomplex C, RelCWComplex.Finite (K : Set X) ∧
      ∀ (L : Subcomplex C), RelCWComplex.Finite (L : Set X) → ∀ i : K ≤ L,
        ¬(ContinuousMap.inclusion i).Nullhomotopic := by
  classical
  simp only [finite_criterion, not_forall, not_exists] at bad
  obtain ⟨K, h, rest⟩ := bad; exact ⟨K, h, rest⟩

end
