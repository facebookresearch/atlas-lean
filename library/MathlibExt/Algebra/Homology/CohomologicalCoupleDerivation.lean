/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedExactIJ
public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivedKExact

/-!
# The actual derived exact-couple stage and its iteration

The derived maps satisfy the three source-authored exactness laws. Their
next E objects are the current native page homology objects. The existential
zero witness is used only in proposition fields of the actual stage data.
Natural-number iteration constructs all derived stages without an expected
spectral-sequence or convergence premise.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The actual maps and exactness laws construct the next exact-couple stage. -/
noncomputable def Stage.derive {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) : Stage (C := C) s (a + s) := by
  let hk : ∀ x, S.nextK x ≫ downMap s S.nextD S.nextIUp x = 0 := fun x => by
    rcases S.nextK_down_exact x with ⟨h, _⟩
    exact h
  refine
    { D := S.nextD
      E := S.nextE
      iUp := S.nextIUp
      j := S.nextJ
      k := S.nextK
      iUp_j := S.nextIUp_nextJ_zero
      j_k := S.nextJ_nextK_zero
      k_down := hk
      exact_iUp_j := S.nextIUp_nextJ_exact
      exact_j_k := S.nextJ_nextK_exact
      exact_k_down := ?_ }
  intro x
  rcases S.nextK_down_exact x with ⟨h, hex⟩
  exact hex

@[simp]
lemma Stage.derive_D {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.derive.D x = S.nextD x := rfl

@[simp]
lemma Stage.derive_E {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.derive.E x = S.page.homology x := rfl

/-- The successor object comparison is earned by the actual derived E definition. -/
noncomputable def Stage.deriveHomologyIso {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.page.homology x ≅ S.derive.page.X x :=
  Iso.refl _

/-- The degree vector of the natural-number derived stages. -/
def degreeStep {κ : Type*} [Add κ] (s a : κ) : ℕ → κ
  | 0 => a
  | n + 1 => degreeStep s a n + s

/-- All natural-number stages are constructed by the actual derivation. -/
noncomputable def Stage.iterate {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) :
    (n : ℕ) → Stage (C := C) s (degreeStep s a n)
  | 0 => S
  | n + 1 => (S.iterate n).derive

@[simp]
lemma Stage.iterate_succ_E {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (n : ℕ) (x : κ) :
    (S.iterate (n + 1)).E x = (S.iterate n).page.homology x := rfl

/-- Each constructed natural stage has the native homology-successor object Iso. -/
noncomputable def Stage.iterateHomologyIso {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (n : ℕ) (x : κ) :
    (S.iterate n).page.homology x ≅ (S.iterate (n + 1)).page.X x :=
  Iso.refl _

end CategoryTheory.CohomologicalCouple
