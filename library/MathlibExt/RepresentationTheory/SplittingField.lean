/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.AbsolutelyIrreducible

/-!
# Splitting fields for the representations of a group

A field `k` is a splitting field for a group `G` when every simple `k[G]`-module stays simple after
extension of scalars to any field extension of `k` (`Representation.IsSplittingField`).
-/

@[expose] public section

open scoped MonoidAlgebra

namespace Representation

universe uK u v

/-- **Splitting field for representations of a finite group.** For a finite group $G$, a field $k$
is a splitting field for $G$ if every simple $k[G]$-module is absolutely simple: after extending
scalars to any field extension $E/k$, the resulting $E[G]$-module remains simple.

A $k[G]$-module is given here as a representation of $G$ on a $k$-vector space $V$, and $E$ acts on
$E \otimes_k V$. The space $V$ ranges over the universe of $k[G]$, which contains a copy of every
simple $k[G]$-module, and $E$ over the chosen universe `Type uK`. The definition does not require
$G$ to be finite.

Source: [Peter Webb, *A Course in Finite Group Representation Theory*, author's prepublication
version of 23 February 2016 (§9.1, p. 141, and §9.2, definition across pp. 141–142, specialized
there to group algebras)][webb2016course]. -/
def IsSplittingField (k : Type u) (G : Type v) [Field k] [Group G] : Prop :=
  ∀ (V : Type max u v) [AddCommGroup V] [Module k V] (ρ : Representation k G V),
    IsSimpleModule k[G] ρ.asModule → IsAbsolutelyIrreducible.{uK} ρ

end Representation
