/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Defs

/-!
# Avoidance for a family of ideals

A set of ideals of a commutative ring satisfies avoidance when every ideal that lies in the union
of its members, taken as subsets of the ring, lies in a single member.

## Main definitions

* `Ideal.SatisfiesAvoidance`: the avoidance property of a set of ideals.

## References

* [A. Tarizadeh and J. Chen, *Avoidance and absorbance*][tarizadeh2021avoidance]
  (not read; unverified).
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- **Avoidance for a family of ideals.** Let $R$ be a commutative ring and let $\mathcal S$ be a
set of ideals of $R$. The family $\mathcal S$ satisfies avoidance if every ideal $J$ of $R$ with
$J \subseteq \bigcup_{K \in \mathcal S} K$ is contained in some $K \in \mathcal S$. The union is a
union of subsets of $R$, not the ideal they generate. If $\mathcal S$ is empty, the union is
empty and contains no ideal, since every ideal contains $0$. The definition is made for every
commutative ring, including the zero ring, which the page excludes by assuming $1 \ne 0$; this is
introduced here.

Source: as defined on the repository page *Avoidance for a family of ideals*
(`avoidance-property.md` in `avoidance-for-families-of-radical-ideals` in
`localization-away-from-an-element-and-prime-avoi` under
`graph/roadmap/RingTheory/ideals-and-constructions/localization-of-rings-and-modules`), which
credits [A. Tarizadeh and J. Chen, *Avoidance and absorbance* (§2, p. 2, opening definition and
ring convention)][tarizadeh2021avoidance] (not read; unverified). -/
@[expose] def SatisfiesAvoidance (S : Set (Ideal R)) : Prop :=
  ∀ J : Ideal R, (J : Set R) ⊆ ⋃ K ∈ S, (K : Set R) → ∃ K ∈ S, J ≤ K

end Ideal
