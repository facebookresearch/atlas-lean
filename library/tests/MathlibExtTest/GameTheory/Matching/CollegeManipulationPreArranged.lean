/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.CollegeManipulation.PreArranged

/-!
# Tests for `MathlibExt.GameTheory.Matching.CollegeManipulation.PreArranged`

* The pre-arranged student is in the set the college gets, which is that student alone when the
  college's quota is one.
* A college that can manipulate via pre-arrangement does so with some student as a pair.
* The colleges' lists in the market without `s` rank the other students and an empty seat as the
  true lists do.
-/

namespace MathlibExtTest.GameTheory.Matching.CollegeManipulationPreArranged

open MathlibExt.Order MathlibExt.GameTheory.Matching.CollegeAdmissions
open MathlibExt.GameTheory.Matching.RuralHospitals

variable {S C : Type*} [Fintype S] [DecidableEq S] [DecidableEq C]

example (M : ResponsiveMarket S C) (φ : Mechanism S C)
    (φ' : (s : S) → Mechanism {t // t ≠ s} C) (c : C) (s : S) :
    s ∈ (M.preArrangement φ φ').preArrangedSet c s :=
  Finset.mem_insert_self _ _

example (M : ResponsiveMarket S C) (φ : Mechanism S C)
    (φ' : (s : S) → Mechanism {t // t ≠ s} C) (c : C) (s : S) (h : M.quota c = 1) :
    (M.preArrangement φ φ').preArrangedSet c s = {s} :=
  (M.preArrangement φ φ').preArrangedSet_of_quota_eq_one c s h

example (M : ResponsiveMarket S C) (φ : Mechanism S C)
    (φ' : (s : S) → Mechanism {t // t ≠ s} C) (c : C)
    (h : (M.preArrangement φ φ').CanManipulate c) :
    ∃ s, (M.preArrangement φ φ').PairManipulates c s := by
  obtain ⟨s, hc, hs⟩ := h
  exact ⟨s, Or.inr hc, hs, Or.inl hc⟩

example (P : StrictTotalOrder (Option S)) (s : S) (t t' : {t // t ≠ s}) :
    ((listWithout P s).lt (some t) (some t') ↔ P.lt (some t.1) (some t'.1)) ∧
      ((listWithout P s).lt (some t) none ↔ P.lt (some t.1) none) :=
  ⟨Iff.rfl, Iff.rfl⟩

end MathlibExtTest.GameTheory.Matching.CollegeManipulationPreArranged
