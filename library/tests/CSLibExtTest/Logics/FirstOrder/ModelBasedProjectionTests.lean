/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ModelBasedProjection

/-!
# Tests for model-based projection

Over the empty language and the empty theory, with one variable `y_0` (`Sum.inl 0`) and one
variable `x_0` (`Sum.inr 0`): for `φ = (y_0 = x_0)`, the map with the single value `⊤` is a
model-based projection for `∃ x_0, φ` and the map with the single value `⊥` is not; for `φ = ⊤`,
the map whose value is `⊤` where `ν(y_0) = ν(x_0)` and `y_0 = y_0` elsewhere is one; for `φ = ⊥`,
every map is a model-based projection for `∃ x_0, φ`.
-/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

/-- The formula `y_0 = x_0` over the empty language. -/
private def eqFormula : Language.empty.Formula (Fin 1 ⊕ Fin 1) :=
  (Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))

/-- The formula `y_0 = x_0` is quantifier free. -/
private theorem eqFormula_isQF : eqFormula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

/-- For `φ = (y_0 = x_0)` over the empty theory, the map with the single value `⊤` is a model-based
projection for `∃ x_0, φ`. -/
example : IsModelBasedProjection.{0, 0, 0} (∅ : Language.empty.Theory) eqFormula
    (fun _ _ _ => ⊤) :=
  isModelBasedProjection_const _ eqFormula_isQF BoundedFormula.IsQF.top fun _ μ => by
    simp only [Formula.realize_top, Formula.realize_iExs, true_iff]
    exact ⟨fun _ => μ 0, by simp [eqFormula]⟩

/-- For `φ = (y_0 = x_0)` over the empty theory, the map with the single value `⊥` is not a
model-based projection for `∃ x_0, φ`. -/
example : ¬IsModelBasedProjection.{0, 0, 0} (∅ : Language.empty.Theory) eqFormula
    (fun _ _ _ => ⊥) := by
  intro hP
  let M : (∅ : Language.empty.Theory).ModelType.{0, 0, 0} := default
  have hν : eqFormula.Realize (fun _ : Fin 1 ⊕ Fin 1 => Classical.arbitrary M) := by
    simp [eqFormula]
  exact Formula.realize_bot.1 (hP.realize M _ hν)

/-- The formula `y_0 = y_0` over the empty language. -/
private def reflFormula : Language.empty.Formula (Fin 1) :=
  (Term.var 0).equal (Term.var 0)

/-- The map sending a valuation `ν` to `⊤` where `ν(y_0) = ν(x_0)` and to `y_0 = y_0` elsewhere. -/
private noncomputable def twoValued (M : (∅ : Language.empty.Theory).ModelType.{0, 0, 0})
    (ν : Fin 1 ⊕ Fin 1 → M) (_ : (⊤ : Language.empty.Formula (Fin 1 ⊕ Fin 1)).Realize ν) :
    Language.empty.Formula (Fin 1) :=
  open Classical in if ν (Sum.inl 0) = ν (Sum.inr 0) then ⊤ else reflFormula

/-- For `φ = ⊤` over the empty theory, the map whose value is `⊤` where `ν(y_0) = ν(x_0)` and
`y_0 = y_0` elsewhere is a model-based projection for `∃ x_0, φ`. -/
example : IsModelBasedProjection.{0, 0, 0} (∅ : Language.empty.Theory) ⊤ twoValued where
  isQF_formula := BoundedFormula.IsQF.top
  isQF M ν h := by
    unfold twoValued
    split_ifs
    · exact BoundedFormula.IsQF.top
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  realize M ν h := by
    unfold twoValued
    split_ifs <;> simp [reflFormula]
  finite_range := (Set.toFinite {⊤, reflFormula}).subset <| by
    rintro _ ⟨M, ν, h, rfl⟩
    unfold twoValued
    split_ifs <;> simp
  exists_realize_iff M μ := by
    simp only [Formula.realize_iExs, Formula.realize_top, exists_const_iff, and_true]
    refine ⟨fun _ => ⟨fun _ => μ 0⟩, fun _ => ⟨M, Sum.elim μ fun _ => μ 0, trivial, ?_⟩⟩
    unfold twoValued
    simp

/-- For `φ = ⊥` over the empty theory, every map is a model-based projection for `∃ x_0, φ`. -/
example (P : ∀ (M : (∅ : Language.empty.Theory).ModelType.{0, 0, 0})
      (ν : Fin 1 ⊕ Fin 1 → M), (⊥ : Language.empty.Formula (Fin 1 ⊕ Fin 1)).Realize ν →
      Language.empty.Formula (Fin 1)) :
    IsModelBasedProjection.{0, 0, 0} ∅ ⊥ P where
  isQF_formula := BoundedFormula.isQF_bot
  isQF _ _ h := (Formula.realize_bot.1 h).elim
  realize _ _ h := (Formula.realize_bot.1 h).elim
  finite_range := Set.finite_empty.subset fun _ ⟨_, _, h, _⟩ => (Formula.realize_bot.1 h).elim
  exists_realize_iff _ μ := by
    simp only [Formula.realize_bot, Formula.realize_iExs, exists_false, IsEmpty.exists_iff]

end Cslib.Logic.FOL
