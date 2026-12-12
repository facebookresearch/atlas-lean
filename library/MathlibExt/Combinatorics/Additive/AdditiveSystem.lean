/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Countable.Defs

/-!
# Additive systems for commutative monoids

An additive system is a countable family of sets whose finitely supported choices sum
bijectively onto the ambient additive commutative monoid. Each set contains zero and at least
one nonzero element. The range of the sum map is the sumset, and injectivity means that the
sumset is direct.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Additive

/-- **Additive system.** Let `A` be a family of subsets of an additive commutative monoid `M`
indexed by a countable type `ι` (possibly finite). The family is an additive system for `M`
if each `A i` contains zero and some nonzero element, and summation of finitely supported
choices `a` with `a i ∈ A i` for all `i` is a bijection onto `M`. Thus the sumset is direct and
equals the whole monoid. See Zabolotskii, *Additive systems for ℤ are undecidable*, Definition 1. -/
def IsAdditiveSystem {ι M : Type*} [AddCommMonoid M] (A : ι → Set M) : Prop :=
  Countable ι ∧ (∀ i, (0 : M) ∈ A i) ∧ (∀ i, ∃ x ∈ A i, x ≠ 0) ∧
    Function.Bijective (fun a : {a : ι →₀ M // ∀ i, a i ∈ A i} => a.val.sum fun _ x => x)

/-- The bijective-sum requirement for an additive system is equivalent to each monoid element
having exactly one finitely supported representation by choices from the given sets. -/
theorem isAdditiveSystem_iff_existsUnique {ι M : Type*} [AddCommMonoid M] (A : ι → Set M) :
    IsAdditiveSystem A ↔
      Countable ι ∧ (∀ i, (0 : M) ∈ A i) ∧ (∀ i, ∃ x ∈ A i, x ≠ 0) ∧
        ∀ m : M, ∃! a : ι →₀ M, (∀ i, a i ∈ A i) ∧ a.sum (fun _ x => x) = m := by
  simp only [IsAdditiveSystem, Function.bijective_iff_existsUnique]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h m
    obtain ⟨a, ha, hu⟩ := h m
    refine ⟨a.val, ⟨a.property, ha⟩, fun b hb => ?_⟩
    exact congrArg Subtype.val (hu ⟨b, hb.1⟩ hb.2)
  · intro h m
    obtain ⟨a, ha, hu⟩ := h m
    exact ⟨⟨a, ha.1⟩, ha.2, fun b hb => Subtype.ext (hu b.val ⟨b.property, hb⟩)⟩

end MathlibExt.Combinatorics.Additive
