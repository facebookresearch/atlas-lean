/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Overrings of an integral domain

`OverringView.contains` tests a unital subring of the chosen fraction field against the fixed
embedding of the domain.
-/

@[expose] public section

namespace OverringView

/-- **Overring of an integral domain.** Let $D$ be a commutative integral domain with fraction
field $K$. A unital subring $S$ of $K$ is an overring of $D$ if it contains the image of $D$
under the given embedding. Both the image itself and all of $K$ are allowed. The underscored
hypotheses specify the domain and its fraction field; the containment test alone only uses
the algebra map.

Source: [Robert W. Gilmer, Jr., *The pseudo-radical of a commutative ring* (§3, definition
immediately before Lemma 1, p. 277)][gilmer1966pseudo] (not read; unverified) -/
def contains (D : Type*) {K : Type*} [CommRing D] [_hD : IsDomain D] [Field K] [Algebra D K]
    [_hK : IsFractionRing D K] (S : Subring K) : Prop :=
  (algebraMap D K).range ≤ S

/-- **Subalgebras and fractions of an overring.** Let $K$ be a fraction field of a commutative
integral domain $D$. The map $D \to K$ is injective. A unital subring $S$ of $K$ is an
overring exactly when it contains the image of each $d \in D$, equivalently when $S$ is the
underlying subring of a unique $D$-subalgebra of $K$. Each such $S$ is a domain with the
same unit as $K$. Both the image of $D$ and $K$ itself are overrings. For each overring $S$,
every $x \in K$ has the form $a/b$ with $a,b \in S$ and $b \ne 0$.

The embedding and fraction assertions use `IsFractionRing.injective` and
`IsFractionRing.div_surjective`. The subalgebra test uses `Set.range_subset_iff`,
`Subalgebra.range_subset`, and `Subalgebra.toSubring_injective`. -/
theorem rules (D K : Type*) [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] :
    Function.Injective (algebraMap D K) ∧
    (∀ S : Subring K, contains D S ↔ ∀ d : D, algebraMap D K d ∈ S) ∧
    (∀ S : Subring K, contains D S ↔ ∃! T : Subalgebra D K, T.toSubring = S) ∧
    (∀ S : Subring K, contains D S → IsDomain S ∧ (1 : K) ∈ S ∧ (S : Set K) ⊆ Set.univ) ∧
    contains D (algebraMap D K).range ∧ contains D (⊤ : Subring K) ∧
    (∀ S : Subring K, contains D S → ∀ x : K, ∃ a b : S, b ≠ 0 ∧ x = (a : K) / (b : K)) := by
  have mem (S : Subring K) : contains D S ↔ ∀ d : D, algebraMap D K d ∈ S :=
    Set.range_subset_iff
  have unique (S : Subring K) : contains D S ↔ ∃! T : Subalgebra D K, T.toSubring = S := by
    constructor
    · intro h
      exact ⟨⟨S.toSubsemiring, (mem S).mp h⟩, rfl, fun T hT => Subalgebra.toSubring_injective hT⟩
    · rintro ⟨T, rfl, _⟩
      exact T.range_subset
  refine ⟨IsFractionRing.injective D K, mem, unique, fun S _ => ⟨inferInstance, S.one_mem,
    Set.subset_univ _⟩, le_rfl, le_top, ?_⟩
  intro S h x
  obtain ⟨T, rfl, _⟩ := (unique S).mp h
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective T x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, he.symm⟩

end OverringView
