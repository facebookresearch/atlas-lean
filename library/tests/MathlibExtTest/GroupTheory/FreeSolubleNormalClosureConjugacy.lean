/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacy

/-!
# A consequence of the counterexample to Kourovka 1.89

Extract a pair with equal normal closures which is neither equal nor inverse, by testing the
failed conjugacies at the identity conjugator.
-/

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted

example : ∃ r l : ℕ, ∃ a b : FreeSolubleGroup r l,
    Subgroup.normalClosure {a} = Subgroup.normalClosure {b} ∧ b ≠ a ∧ b⁻¹ ≠ a := by
  classical
  have hn := freeSolubleSameNormalClosureConjugate_refuted
  unfold freeSolubleSameNormalClosureConjugate at hn
  push Not at hn
  obtain ⟨r, l, a, b, hclosure, h⟩ := hn
  exact ⟨r, l, a, b, hclosure, by simpa using h 1⟩
