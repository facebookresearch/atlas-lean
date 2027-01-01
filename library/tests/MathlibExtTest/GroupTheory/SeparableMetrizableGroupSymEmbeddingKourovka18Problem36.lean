/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SeparableMetrizableGroupSymEmbeddingKourovka18Problem36
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for separable metrizable groups and the permutations of `ℕ`

The refutation in existential form, a standard uncountable group that satisfies the hypotheses of
the claim, and the embedding of every countable group, by which a counterexample is uncountable.
-/

open MathlibExt.GroupTheory.SeparableMetrizableGroupSymEmbeddingKourovka18Problem36Wanted

/-- The refutation supplies a separable metrizable topological group without an embedding. -/
example : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧
    TopologicalSpace.MetrizableSpace G ∧ TopologicalSpace.SeparableSpace G ∧
      ∀ f : G →* Equiv.Perm ℕ, ¬ Function.Injective f := by
  by_contra! h
  exact separableMetrizableGroupEmbedsInSym_refuted fun G _ ⟨t, h₁, h₂, h₃⟩ ↦ h G _ t h₁ h₂ h₃

/-- The real line satisfies the hypotheses of the claim. -/
example : IsTopologicalGroup (Multiplicative ℝ) ∧
    TopologicalSpace.MetrizableSpace (Multiplicative ℝ) ∧
      TopologicalSpace.SeparableSpace (Multiplicative ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Every countable group embeds in `Sym(ℕ)`. -/
private theorem exists_injective_of_countable (G : Type) [Group G] [Countable G] :
    ∃ f : G →* Equiv.Perm ℕ, Function.Injective f := by
  obtain ⟨e⟩ : Nonempty (G ⊕ ℕ ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨e.permCongrHom.toMonoidHom.comp ((Equiv.Perm.sumCongrHom G ℕ).comp
    ((MonoidHom.inl _ _).comp (MulAction.toPermHom G G))), ?_⟩
  exact e.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    fun _ _ h ↦ MulAction.toPerm_injective (congrArg Prod.fst h))

/-- A counterexample to the claim is uncountable. -/
example : ∃ (G : Type) (_ : Group G), Uncountable G ∧
    ∀ f : G →* Equiv.Perm ℕ, ¬ Function.Injective f := by
  by_contra! h
  refine separableMetrizableGroupEmbedsInSym_refuted fun G _ _ ↦ ?_
  by_cases hG : Countable G
  · exact exists_injective_of_countable G
  · exact h G _ (not_countable_iff.1 hG)
