/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Basic.Finite.Defs
public import MathlibExt.TheoryOfComputation.GreensRelations

/-!
# Green's relations and `𝒥`-trivial monoids

Green's relation `𝓙` on a semigroup and the triviality predicates
corresponding to `𝓛`, `𝓡`, `𝓙` and `𝓗`. Green's relations `𝓛`, `𝓡` and `𝓗`
are defined in `MathlibExt.TheoryOfComputation.GreensRelations`, and the
theorem that in a finite semigroup the `𝓗`-class of an idempotent is a group
with that idempotent as identity is proved there.
-/

@[expose] public section

namespace Cslib.GreensRelationsWanted

/-- **Green's relation $\mathcal{J}$.**
Green's J-relation on a semigroup `S`: `s` and `t` are J-related when
each is a two-sided multiple of the other over `S¹` (here `WithOne S`).
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations). -/
public def greensJ (S : Type*) [Semigroup S] (s t : S) : Prop :=
  ∃ x y u v : WithOne S, (s : WithOne S) = x * (t : WithOne S) * y ∧
    (t : WithOne S) = u * (s : WithOne S) * v

/-- **$\mathcal{L}$-trivial semigroup.**
A semigroup is L-trivial when Green's L-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsLTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, MetaMathlibExt.greensL S s t ↔ s = t

/-- **$\mathcal{R}$-trivial semigroup.**
A semigroup is R-trivial when Green's R-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsRTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, MetaMathlibExt.greensR S s t ↔ s = t

/-- **$\mathcal{J}$-trivial semigroup.**
A semigroup (in particular a monoid) is J-trivial when Green's J-relation
is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsJTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, greensJ S s t ↔ s = t

/-- **$\mathcal{H}$-trivial semigroup.**
A semigroup is H-trivial when Green's H-relation is the identity relation.
Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8. -/
public def IsHTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ s t : S, MetaMathlibExt.greensH S s t ↔ s = t

end Cslib.GreensRelationsWanted
