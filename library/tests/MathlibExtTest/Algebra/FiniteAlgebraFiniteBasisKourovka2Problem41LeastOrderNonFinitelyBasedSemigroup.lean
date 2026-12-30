/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41LeastOrderNonFinitelyBasedSemigroup

/-! # Consequences of the least order of a semigroup without a finite basis of identities -/

namespace MathlibExtTest.Algebra
namespace FiniteAlgebraFiniteBasisKourovka2Problem41LeastOrderNonFinitelyBasedSemigroup

open MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted

/-- A finite semigroup with at most five elements has a finite basis of identities. -/
theorem finitelyBased_of_card_le_five (S : Type) [Semigroup S] [Finite S] (h : Nat.card S ≤ 5) :
    SemigroupFinitelyBased S := by
  by_contra hS
  have := leastOrderNonFinitelyBasedSemigroup_holds.2 ⟨S, inferInstance, inferInstance, rfl, hS⟩
  omega

/-- The bound applies to the empty semigroup. -/
example [Semigroup Empty] : SemigroupFinitelyBased Empty :=
  finitelyBased_of_card_le_five Empty (by simp)

/-- The bound applies to every semigroup whose elements are the two truth values. -/
example [Semigroup Bool] : SemigroupFinitelyBased Bool :=
  finitelyBased_of_card_le_five Bool (by simp)

/-- For some semigroup with six elements, no finite set of its identities implies all of them. -/
example : ∃ (S : Type) (_ : Semigroup S), Nat.card S = 6 ∧
    ∀ B : Finset (FreeSemigroup ℕ × FreeSemigroup ℕ), (∀ e ∈ B, SemigroupSatisfies S e) →
      ∃ (T : Type) (_ : Semigroup T) (e : FreeSemigroup ℕ × FreeSemigroup ℕ),
        (∀ d ∈ B, SemigroupSatisfies T d) ∧ SemigroupSatisfies S e ∧ ¬ SemigroupSatisfies T e := by
  obtain ⟨S, hS, -, hc, h⟩ := leastOrderNonFinitelyBasedSemigroup_holds.1
  refine ⟨S, hS, hc, fun B hB => ?_⟩
  by_contra hcon
  refine h ⟨B, hB, fun T hT hTB e he => ?_⟩
  by_contra hTe
  exact hcon ⟨T, hT, e, hTB, he, hTe⟩

end FiniteAlgebraFiniteBasisKourovka2Problem41LeastOrderNonFinitelyBasedSemigroup
end MathlibExtTest.Algebra
