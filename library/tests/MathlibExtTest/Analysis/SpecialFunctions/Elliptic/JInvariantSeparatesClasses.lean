/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantSeparatesClasses

open scoped Pointwise

/-- Equal `j`-invariants give a scaling factor in the subfield. -/
example (K : Subfield ℂ) {L L' : PeriodPair} (hL : (L.lattice : Set ℂ) ⊆ K)
    (hL' : (L'.lattice : Set ℂ) ⊆ K) (h : L.jInvariant = L'.jInvariant) :
    ∃ c ∈ K, c ≠ 0 ∧ (L'.lattice : Set ℂ) = c • (L.lattice : Set ℂ) :=
  (PeriodPair.jInvariant_eq_iff_exists_mem_subfield K hL hL').1 h

/-- Over `K = ⊤` the statement is `PeriodPair.jInvariant_eq_iff_isHomothetic`. -/
example {L L' : PeriodPair} (h : L.IsHomothetic L') : L.jInvariant = L'.jInvariant :=
  (PeriodPair.jInvariant_eq_iff_exists_mem_subfield ⊤ (fun _ _ => trivial)
    (fun _ _ => trivial)).2 (by
      obtain ⟨c, hc, hcL⟩ := h
      exact ⟨c, trivial, hc, hcL⟩)
