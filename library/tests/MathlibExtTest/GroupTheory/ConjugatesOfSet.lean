/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.ConjAct
import MathlibExt.GroupTheory.ConjugatesOfSet

/-!
# Tests for the smallest conjugation-stable set containing a subset

* The set of conjugates of $X$ is $\{gxg^{-1} : x \in X,\ g \in G\}$.
* For a single element $a$ it is the conjugacy class of $a$.
* The empty set is its own set of conjugates, and so is every subset of a commutative group, since
  such sets are already conjugation-stable.
* The least set is the same when the inner automorphisms are asked to map the sets onto
  themselves.
-/

namespace MathlibExtTest.GroupTheory.ConjugatesOfSet

open Group

variable {G : Type*} [Group G]

/-- The set of conjugates of `X` is `{g * x * g⁻¹ | x ∈ X, g ∈ G}`. -/
example (X : Set G) : conjugatesOfSet X = {y | ∃ x ∈ X, ∃ g : G, g * x * g⁻¹ = y} := by
  ext y
  simp [mem_conjugatesOfSet_iff, isConj_iff]

/-- For a single element `a`, the set of conjugates is the conjugacy class of `a`. -/
example (a : G) : conjugatesOfSet ({a} : Set G) = {b | IsConj a b} := by
  ext b
  simp [mem_conjugatesOfSet_iff]

/-- The empty set is conjugation-stable, so it is its own set of conjugates. -/
example : conjugatesOfSet (∅ : Set G) = ∅ :=
  Set.eq_empty_of_subset_empty ((isLeast_conjugatesOfSet ∅).2 ⟨subset_rfl, fun _ => by simp⟩)

/-- In a commutative group every subset is conjugation-stable, so it is its own set of
conjugates. -/
example {A : Type*} [CommGroup A] (X : Set A) : conjugatesOfSet X = X := by
  refine subset_antisymm ((isLeast_conjugatesOfSet X).2 ⟨subset_rfl, fun g => ?_⟩)
    subset_conjugatesOfSet
  rintro _ ⟨x, hx, rfl⟩
  simpa [MulAut.conj_apply, mul_comm g x] using hx

/-- The conjugacy class of `a` is the least set containing `a` that every inner automorphism maps
onto itself. -/
example (a : G) :
    IsLeast {T : Set G | {a} ⊆ T ∧ ∀ g : G, MulAut.conj g '' T = T}
      (conjugatesOfSet ({a} : Set G)) := by
  have h (T : Set G) :
      (∀ g : G, MulAut.conj g '' T ⊆ T) ↔ ∀ g : G, MulAut.conj g '' T = T :=
    MulAction.isInvariantBlock_iff_isFixedBlock (G := ConjAct G) (B := T)
  simpa only [← h] using isLeast_conjugatesOfSet ({a} : Set G)

end MathlibExtTest.GroupTheory.ConjugatesOfSet
