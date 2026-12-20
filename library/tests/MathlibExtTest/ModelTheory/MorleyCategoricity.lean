/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.ModelTheory.MorleyCategoricity
import MathlibExt.ModelTheory.Morley.Basic
import MathlibExt.ModelTheory.Morley.NoVaughtianPair
import MathlibExt.ModelTheory.Morley.OmegaStableOfCategorical
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

/-!
# Tests for Morley's categoricity theorem

Morley's theorem and its two intermediate results applied to the theory of algebraically closed
fields of characteristic `0` and to the theory of infinite sets, and small checks of the basic
notions (definable sets, algebraic closure, partial elementary maps).
-/

namespace MathlibExtTest.MorleyCategoricity

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field
open MathlibExt.ModelTheory.MorleyCategoricityWanted.ModelTheory

/-- The language of rings is countable. -/
theorem card_ring_le_aleph0 : Language.ring.card ≤ ℵ₀ := by
  simp [card_ring]

/-- Every model of `ACF 0` is infinite. -/
theorem infinite_of_ACF_zero : ∀ M : Theory.ModelType.{0, 0, 0} (Theory.ACF 0), Infinite M := by
  rintro ⟨M⟩
  let _ := fieldOfModelACF 0 M
  have := modelField_of_modelACF 0 M
  let _ := compatibleRingOfModelField M
  have := isAlgClosed_of_model_ACF 0 M
  infer_instance

-- Morley's theorem for `ACF 0`: `ℵ₁`-categoricity alone gives categoricity in every uncountable
-- cardinal.
example {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) : μ.Categorical (Theory.ACF 0) :=
  morley_categoricity_theorem Language.ring card_ring_le_aleph0 _ (ACF_isComplete (Or.inr rfl))
    infinite_of_ACF_zero aleph0_lt_aleph_one (ACF_categorical _ aleph0_lt_aleph_one) hμ

-- `ACF 0` is `ω`-stable: it has countably many `n`-types over every countable parameter set.
example : (Theory.ACF 0).OmegaStable :=
  Theory.omegaStable_of_categorical card_ring_le_aleph0 _ infinite_of_ACF_zero
    aleph0_lt_aleph_one (ACF_categorical _ aleph0_lt_aleph_one)

-- `ACF 0` has no Vaughtian pair.
example : ¬ (Theory.ACF 0).HasVaughtianPair :=
  Theory.not_hasVaughtianPair_of_categorical card_ring_le_aleph0 _ infinite_of_ACF_zero
    aleph0_lt_aleph_one (ACF_categorical _ aleph0_lt_aleph_one)

-- The theory of infinite sets in the empty language has no Vaughtian pair.
example : ¬ Language.empty.infiniteTheory.HasVaughtianPair :=
  Theory.not_hasVaughtianPair_of_categorical (by simp) _
    (fun M => (model_infiniteTheory_iff Language.empty).1 M.is_model) aleph0_lt_aleph_one
    (empty_theory_categorical _ _)

-- The formula `x = y₀` with the parameter `a₀` for `y₀` defines the singleton `{a₀}`.
example {L : Language} {M : Type*} [L.Structure M] (a : Fin 1 → M) :
    defSet ((Term.var (Sum.inl ()) : L.Term (Unit ⊕ Fin 1)).equal (Term.var (Sum.inr 0))) a =
      {a 0} := by
  ext x
  simp [defSet]

-- Every parameter set lies in its algebraic closure.
example {L : Language} {M : Type*} [L.Structure M] (A : Set M) : A ⊆ L.acl A :=
  subset_acl

-- The restriction of an elementary embedding to a set is partial elementary, hence injective.
example {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] (j : M ↪ₑ[L] N)
    (A : Set M) : Function.Injective (fun a : A => j a) :=
  (j.isPartialElementary A).injective

end MathlibExtTest.MorleyCategoricity
