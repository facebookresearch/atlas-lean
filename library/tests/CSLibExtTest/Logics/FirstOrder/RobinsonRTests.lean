/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.RobinsonR

namespace RobinsonRTest

open FirstOrder FirstOrder.Language Cslib.Logic.FOL Cslib.Logic.FOL.Arithmetic

/-- The standard model satisfies every axiom of R. -/
example : ∀ ψ ∈ RTheory, (ℕ ⊨ ψ) :=
  nat_models_R

/-- The first schema at `m = 2`, `n = 3` is an axiom: `2 + 3 = 5`. -/
example : eqF (tAdd ((numeral 2).relabel Sum.inl) ((numeral 3).relabel Sum.inl))
    ((numeral 5).relabel Sum.inl) ∈ RTheory :=
  Or.inl ⟨2, 3, rfl⟩

/-- The third schema needs `m ≠ n`: the sentence `1 ≠ 1` fails in `ℕ`, which satisfies every axiom
of R, so it is not an axiom. -/
example : (eqF ((numeral 1).relabel Sum.inl) ((numeral 1).relabel Sum.inl) :
    ArithmeticLanguage.Sentence).not ∉ RTheory := by
  intro h
  have h1 := nat_models_R _ h
  rw [sentence_realize_iff] at h1
  exact h1 rfl

/-- At `n = 0` the disjunction of the fourth schema is the single equation `x = 0`. -/
example : eqNumeralDisj (k := 1) (bvar 0) 0 = eqF (bvar 0) ((numeral 0).relabel Sum.inl) :=
  rfl

/-- At `n = 1` it is `x = 0 ∨ x = 1`, with no other disjunct. -/
example : eqNumeralDisj (k := 1) (bvar 0) 1 =
    eqF (bvar 0) ((numeral 0).relabel Sum.inl) ⊔ eqF (bvar 0) ((numeral 1).relabel Sum.inl) :=
  rfl

/-- The fourth schema at `n = 0` is an axiom, and it holds in `ℕ`: every `x ≤ 0` is `0`. -/
example : ℕ ⊨ (((leF (bvar 0) ((numeral 0).relabel Sum.inl)).imp
    (eqNumeralDisj (bvar 0) 0)).all : ArithmeticLanguage.Sentence) :=
  nat_models_R _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))

/-- In `ℕ`, `2 ≤ 3` holds as the formula `∃ z, z + 2 = 3`, and `3 ≤ 2` does not. -/
example (v : Empty → ℕ) :
    (leF (k := 0) ((numeral 2).relabel Sum.inl) ((numeral 3).relabel Sum.inl)).Realize v
        default ∧
      ¬ (leF (k := 0) ((numeral 3).relabel Sum.inl) ((numeral 2).relabel Sum.inl)).Realize v
        default := by
  rw [realize_leF, realize_leF, realize_relabel_numeral, realize_relabel_numeral]
  omega

end RobinsonRTest
