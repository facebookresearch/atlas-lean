/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Markov properties of finitely presented groups

`Group.IsMarkovProperty` takes a predicate on finitely presented groups in one universe.
-/

@[expose] public section

universe u

namespace Group

/-- A property $P$ of finitely presented groups is a **Markov property** if it is invariant
under group isomorphisms, some finitely presented group has $P$, and there is a finitely
presented group $H$ that admits no injective homomorphism into any finitely presented group
with $P$. All groups lie in one fixed universe. A group is finitely presented if it is
isomorphic to the quotient of a free group on finitely many generators by the normal closure
of finitely many relators. Either finite set may be empty.

Source: [B. Poonen, *Undecidable problems: a sampler*
(arXiv:1204.0299v2, §§6.1 and 6.4)][poonen2014undecidableProblemsSampler] (not read; unverified). -/
def IsMarkovProperty (P : ∀ (G : Type u) [Group G] [IsFinitelyPresented G], Prop) : Prop :=
  (∀ (G K : Type u) [Group G] [Group K] [IsFinitelyPresented G] [IsFinitelyPresented K],
    (G ≃* K) → (P G ↔ P K)) ∧
  (∃ (G : Type u) (_ : Group G) (_ : IsFinitelyPresented G), P G) ∧
  ∃ (H : Type u) (_ : Group H) (_ : IsFinitelyPresented H),
    ∀ (K : Type u) [Group K] [IsFinitelyPresented K], P K → ∀ f : H →* K, ¬ Function.Injective f

end Group
