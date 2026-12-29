/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.SoundnessViaConcretization

/-!
# Tests for soundness via concretization

Check each direction with independently chosen input and output lattices, and the fixed-point
criterion without a transformer soundness hypothesis.
-/

namespace Cslib.AbstractInterpretation.Tests

variable {C A C' A' : Type*} [CompleteLattice C] [CompleteLattice A]
  [CompleteLattice C'] [CompleteLattice A']
  {α : C →o A} {γ : A →o C} {α' : C' →o A'} {γ' : A' →o C'}

example (h : GaloisConnection α γ) (h' : GaloisConnection α' γ')
    (c : C →o C') (a : A →o A') (hs : ∀ x, α' (c x) ≤ a (α x)) :
    ∀ y, c (γ y) ≤ γ' (a y) :=
  (soundness_via_concretization.1 h h' c a).mp hs

example (h : GaloisConnection α γ) (h' : GaloisConnection α' γ')
    (c : C →o C') (a : A →o A') (hs : ∀ y, c (γ y) ≤ γ' (a y)) :
    ∀ x, α' (c x) ≤ a (α x) :=
  (soundness_via_concretization.1 h h' c a).mpr hs

example (h : GaloisConnection α γ) (c : C →o C) (a : A →o A) :
    α c.lfp ≤ a.lfp ↔ c.lfp ≤ γ a.lfp :=
  soundness_via_concretization.{_, _, 0, 0}.2.1 h c a

-- Extract the failure of the reversed transformer test without the fixed-point conditions.
example : ∃ (C A : Type) (_ : CompleteLattice C) (_ : CompleteLattice A)
    (α : C →o A) (γ : A →o C) (c : C →o C) (a : A →o A),
    GaloisConnection α γ ∧ (∀ x, a (α x) ≤ α (c x)) ∧ ¬ (∀ y, γ (a y) ≤ c (γ y)) := by
  obtain ⟨C, A, lC, lA, α, γ, c, a, h, hc, hn, _, _⟩ :=
    soundness_via_concretization.{0, 0, 0, 0}.2.2
  exact ⟨C, A, lC, lA, α, γ, c, a, h, hc, hn⟩

end Cslib.AbstractInterpretation.Tests
