/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.HoareTotal
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Hom.Bounded

/-!
# Monotone predicate transformers

We order predicates by inclusion. Refinement is the pointwise order on
transformers, which is equivalent to preservation of total-correctness triples.
-/

@[expose] public section

namespace Cslib.Languages

/-- A monotone predicate transformer sends subsets of the state space to subsets
and preserves inclusion. Its refinement order is the existing pointwise order
`S ≤ T`, meaning `S R ⊆ T R` for every predicate `R` (`OrderHom.le_def`).
A transformer need not preserve the empty set.

Source: V. Preoteasa, [*Algebra of Monotonic Boolean
Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive
of Formal Proofs*, 2011, release of 26 October 2026. For the powerset instance:
`Mono_Bool_Tran.thy`, `MonoTran` and `less_eq_MonoTran` (lines 126–147); `Statements.thy`, `wp`,
`Assertion_wp` and `hoare` (lines 59–60 and 131–136) for the triple. (not read; unverified)

Source: C. Morgan,
[*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/),
second edition, 1998 web text, §23.2, p. 250 (total correctness), Definition 23.3, p. 252
(refinement), and Definition 23.6, p. 254 (the strictness condition, called feasibility, and
miracles). (not read; unverified) -/
abbrev PredicateTransformer (State : Type*) := Set State →o Set State

namespace PredicateTransformer

variable {State : Type*}

/-- The total-correctness triple with precondition `P`, transformer `S` and
postcondition `Q` holds when `P` is contained in `S Q`.

Source: V. Preoteasa, [*Algebra of Monotonic Boolean
Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive
of Formal Proofs*, 2011, release of 26 October 2026. For the powerset instance:
`Mono_Bool_Tran.thy`, `MonoTran` and `less_eq_MonoTran` (lines 126–147); `Statements.thy`, `wp`,
`Assertion_wp` and `hoare` (lines 59–60 and 131–136) for the triple. (not read; unverified)

Source: C. Morgan,
[*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/),
second edition, 1998 web text, §23.2, p. 250 (total correctness), Definition 23.3, p. 252
(refinement), and Definition 23.6, p. 254 (the strictness condition, called feasibility, and
miracles). (not read; unverified) -/
def Triple (P : Set State) (S : PredicateTransformer State) (Q : Set State) : Prop :=
  P ⊆ S Q

/-- A strict predicate transformer takes the empty postcondition to the empty set.

Source: C. Morgan,
[*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/),
second edition, 1998 web text, §23.2, p. 250 (total correctness), Definition 23.3, p. 252
(refinement), and Definition 23.6, p. 254 (the strictness condition, called feasibility, and
miracles). (not read; unverified) -/
def Strict (S : PredicateTransformer State) : Prop := S ∅ = ∅

/-- A miraculous predicate transformer fails the strictness condition.

Source: C. Morgan,
[*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/),
second edition, 1998 web text, §23.2, p. 250 (total correctness), Definition 23.3, p. 252
(refinement), and Definition 23.6, p. 254 (the strictness condition, called feasibility, and
miracles). (not read; unverified) -/
def Miraculous (S : PredicateTransformer State) : Prop := ¬ Strict S

/-- Refinement holds exactly when every total-correctness triple for `S`
also holds for `T` with the same precondition and postcondition. -/
theorem le_iff_triple (S T : PredicateTransformer State) :
    S ≤ T ↔ ∀ P Q, Triple P S Q → Triple P T Q := by
  constructor
  · exact fun h _ Q hP => Set.Subset.trans hP (h Q)
  · exact fun h Q => h (S Q) Q Set.Subset.rfl

/-- A triple for the composition `S.comp T` holds exactly when an intermediate
predicate connects a triple for `S` to a triple for `T`. -/
theorem triple_comp_iff (P Q : Set State) (S T : PredicateTransformer State) :
    Triple P (S.comp T) Q ↔ ∃ R, Triple P S R ∧ Triple R T Q := by
  constructor
  · exact fun h => ⟨T Q, h, Set.Subset.rfl⟩
  · rintro ⟨R, hP, hR⟩
    exact Set.Subset.trans hP (S.monotone hR)

/-- A transformer is strict exactly when its underlying function can be
bundled as a bottom-preserving map. -/
theorem strict_iff_exists_botHom (S : PredicateTransformer State) :
    Strict S ↔ ∃ f : BotHom (Set State) (Set State), ⇑f = ⇑S := by
  constructor
  · exact fun h => ⟨⟨S, h⟩, rfl⟩
  · rintro ⟨f, hf⟩
    exact (congrFun hf ∅).symm.trans (map_bot f)

/-- A transformer is strict iff every valid triple with empty postcondition
has empty precondition. -/
theorem strict_iff_triple_empty (S : PredicateTransformer State) :
    Strict S ↔ ∀ P, Triple P S ∅ → P = ∅ := by
  constructor
  · intro h P hP
    exact Set.eq_empty_of_subset_empty (Set.Subset.trans hP (le_of_eq h))
  · exact fun h => h (S ∅) Set.Subset.rfl

/-- A miraculous transformer exists exactly when the state type is nonempty. -/
theorem exists_miraculous_iff :
    (∃ S : PredicateTransformer State, Miraculous S) ↔ Nonempty State := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨s, _⟩ := Set.nonempty_iff_ne_empty.mpr (show S ∅ ≠ ∅ from hS)
    exact ⟨s⟩
  · rintro ⟨s⟩
    exact ⟨OrderHom.const (Set State) Set.univ, Set.nonempty_iff_ne_empty.mp ⟨s, trivial⟩⟩

/-- The total weakest precondition of an IMP command as an order homomorphism,
using `IMP.wp.monotone`. -/
def ofIMP (c : IMP.Cmd) : PredicateTransformer IMP.State where
  toFun Q := {s | IMP.wp c (fun t => t ∈ Q) s}
  monotone' := fun _ _ h => IMP.wp.monotone h

/-- A triple for an IMP weakest precondition is exactly total correctness of
the command, by `IMP.wp.tvalid_iff` with the two sets as assertions. -/
theorem triple_ofIMP_iff (P Q : Set IMP.State) (c : IMP.Cmd) :
    Triple P (ofIMP c) Q ↔ IMP.TValid (fun s => s ∈ P) c (fun s => s ∈ Q) :=
  IMP.wp.tvalid_iff.symm

end PredicateTransformer

end Cslib.Languages
