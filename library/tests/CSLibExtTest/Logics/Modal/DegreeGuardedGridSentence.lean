/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.DegreeGuardedGridSentence

/-! # Semantics of the degree-guarded grid sentence -/

namespace CSLibExtTest.Logics.Modal.DegreeGuardedGridSentence

open FirstOrder.Language Cslib.Modal MathlibExt.Logic.DegreeGuardedTransGridWanted

-- Spell out all twelve variables to check that only witnesses within a group are compared.
example {W : Type*} (R : W → W → Prop) :
    @Sentence.Realize frameLanguage W (frameStructure R) degreeGuardedGridSentence ↔
      ∀ x y u z a b c d e f g h : W, R x y → R x u → R u z →
        R x a → R x b → a ≠ b →
        R u c → R u d → R u e → R u f → c ≠ d → c ≠ e → c ≠ f → d ≠ e → d ≠ f → e ≠ f →
        R z g → R z h → g ≠ h → R y z := by
  simp only [Sentence.Realize, degreeGuardedGridSentence, BoundedFormula.realize_alls,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  simp [degGe, List.finRange_succ, List.product, and_imp]
  rfl

end CSLibExtTest.Logics.Modal.DegreeGuardedGridSentence
