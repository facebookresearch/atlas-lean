/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ZeroSet

/-!
# Reducibility of analytic set germs

Two sets represent the same germ at a point `p` of `ℂⁿ` when they agree on a neighbourhood of `p`.
The germ of a set at `p` is analytic when, after translating `p` to the origin, the set agrees near
the origin with the common zero set of an ideal of convergent germs. An analytic germ is reducible
when it is the union of two analytic germs neither of which contains the other, and irreducible
otherwise.

## Main definitions

* `MathlibExt.SeveralComplexVariables.IsReducibleAnalyticGermAt X p`: the germ of `X` at `p` is
  analytic and reducible.
* `MathlibExt.SeveralComplexVariables.IsAnalyticGermAt`,
  `MathlibExt.SeveralComplexVariables.IsIrreducibleAnalyticGermAt`: analytic germs and irreducible
  analytic germs.

## Implementation notes

Points of `ℂⁿ` are functions `Fin n → ℂ`. Germs at `p` are compared through the neighbourhood
filter `𝓝 p`: two sets have the same germ when `X =ᶠ[𝓝 p] Y`, the germ of `Y` is contained in that
of `Z` when `Y ≤ᶠ[𝓝 p] Z`, and the union of two germs is the germ of the union. An analytic set near
the origin is read through `holomorphicGerms.zeroSet`: the set agrees near `0` with the zero set
`Z(I)` of an ideal `I` of `holomorphicGerms n`, which near `0` is the common zero set of the
elements of `I`, and also that of finitely many of them since the ring is Noetherian. The germ at
`p` is read at the origin after the translation `z ↦ z + p`. A reducible germ is required to be
analytic itself, and an irreducible germ is an analytic germ that is not reducible.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§6.1, Definition 6.1.3, p. 168; §6.5,
  Definition 6.5.1, p. 182; §6.7, Definition 6.7.1, p. 193) (not read; unverified)][lebl2026scv]
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

-- The germ of `X` at `p` is analytic: after translating `p` to the origin, `X` agrees near the
-- origin with the zero set of an ideal of convergent germs.
@[nolint docBlame]
def IsAnalyticGermAt (X : Set (Fin n → ℂ)) (p : Fin n → ℂ) : Prop :=
  ∃ I : Ideal (holomorphicGerms n), (fun z => z + p) ⁻¹' X =ᶠ[𝓝 0] holomorphicGerms.zeroSet I

/-- **Reducibility and irreducibility of an analytic set germ.** Two analytic sets near
$p \in \mathbb C^n$ represent the same germ if they agree on some neighborhood of $p$. Here an
analytic set is locally the common zero set of holomorphic functions. Inclusion and union of germs
are tested after restricting representatives to a common neighborhood. A germ $(X, p)$ is reducible
if it is the union of two analytic subgerms, neither contained in the other. Otherwise it is
irreducible. In contrast, a decomposition in a fixed ambient open set requires analytic subsets on
that entire open set. In this definition, the germ of $X$ at $p$ is analytic when, after
translating $p$ to the origin, $X$ agrees near the origin with the common zero set of an ideal of
holomorphic germs at the origin; and $(X, p)$ is reducible when it is analytic and agrees near $p$
with the union of two analytic germs at $p$, neither of which is contained in the other near $p$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§6.1, Definition 6.1.3, p. 168; §6.5,
Definition 6.5.1, p. 182; §6.7, Definition 6.7.1, p. 193) (not read; unverified)][lebl2026scv]. -/
def IsReducibleAnalyticGermAt (X : Set (Fin n → ℂ)) (p : Fin n → ℂ) : Prop :=
  IsAnalyticGermAt X p ∧ ∃ Y Z : Set (Fin n → ℂ), IsAnalyticGermAt Y p ∧ IsAnalyticGermAt Z p ∧
    X =ᶠ[𝓝 p] (Y ∪ Z : Set (Fin n → ℂ)) ∧ ¬ Y ≤ᶠ[𝓝 p] Z ∧ ¬ Z ≤ᶠ[𝓝 p] Y

-- The germ of `X` at `p` is irreducible: it is analytic and not reducible.
@[nolint docBlame]
def IsIrreducibleAnalyticGermAt (X : Set (Fin n → ℂ)) (p : Fin n → ℂ) : Prop :=
  IsAnalyticGermAt X p ∧ ¬ IsReducibleAnalyticGermAt X p

end MathlibExt.SeveralComplexVariables
