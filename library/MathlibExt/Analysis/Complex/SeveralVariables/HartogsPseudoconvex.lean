/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HermitianLocalChernModels

/-!
# Hartogs pseudoconvexity by a continuous exhaustion

A domain $U \subseteq \mathbb{C}^n$, that is, a nonempty connected open set, is Hartogs
pseudoconvex if it admits a continuous function $u \colon U \to \mathbb{R}$ that is
plurisubharmonic and an exhaustion. Plurisubharmonic means that for all $a, b \in \mathbb{C}^n$ the
restriction $\zeta \mapsto u(a + b\zeta)$ to the open set
$\Omega = \{\zeta \in \mathbb{C} : a + b\zeta \in U\}$ satisfies the submean inequality on every
disc whose closure lies in $\Omega$: its value at the centre is at most its average over the
boundary circle. Exhaustion means that for every real $r$ the closure in $\mathbb{C}^n$ of
$\{z \in U : u(z) < r\}$ is compact and contained in $U$.

## Main definitions

* `MathlibExt.SeveralComplexVariables.IsHartogsPseudoconvex`: Hartogs pseudoconvex domains.

## Implementation notes

Points of $\mathbb{C}^n$ are those of `Fin n → ℂ`. A domain is a set that is open and connected,
and `IsConnected` includes being nonempty. The function $u$ is a function on all of
$\mathbb{C}^n$, but only its values on $U$ enter (its continuity on $U$, the submean test on discs
in $U$ and the sublevel sets in $U$), so it stands for the page's $u \colon U \to \mathbb{R}$.

The plurisubharmonicity is
`MathlibExt.AlgebraicGeometry.HermitianLocalChernModels.IsPlurisubharmonic`: continuity on $U$
and, for all $z, w \in \mathbb{C}^n$ and $r > 0$ such that $z + tw \in U$ whenever $|t| \le r$,
the integrability of $t \mapsto u(z + tw)$ on the circle $|t| = r$, and $u(z)$ is at most the
average of $u(z + tw)$ over that circle. The integrability follows from the continuity, and the
test is the page's slice test. For the slice through $a$ in direction $b$ and
the disc of centre $\zeta_0$ and radius $r$ whose closure lies in $\Omega$, take $z = a + \zeta_0 b$
and $w = b$; conversely, $z$, $w$ and $r$ give the slice through $a = z$ in direction $b = w$ and
the disc of centre $0$ and radius $r$. The direction $b = 0$ is included on both sides: its slice
is constant, and the inequality holds trivially.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.4, Proposition 2.4.3(ii), p. 81;
  Exercise 2.4.8; Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92, and
  p. 90)][lebl2026scv] (not read; unverified)
-/

@[expose] public section

open MathlibExt.AlgebraicGeometry.HermitianLocalChernModels (IsPlurisubharmonic)

namespace MathlibExt.SeveralComplexVariables

/-- **Hartogs pseudoconvex domain.** A set $U \subseteq \mathbb{C}^n$ is a Hartogs pseudoconvex
domain if it is a domain (nonempty, open and connected) and admits a function $u$, continuous on
$U$, with two properties. It is plurisubharmonic on $U$: for all $a, b \in \mathbb{C}^n$ the
restriction $\zeta \mapsto u(a + b\zeta)$ to the open set of the $\zeta \in \mathbb{C}$ with
$a + b\zeta \in U$ satisfies the submean inequality on every disc whose closure lies in that set,
that is, its value at the centre of the disc is at most its average over the boundary circle. And
it is an exhaustion: for every real $r$, the closure in $\mathbb{C}^n$ of $\{z \in U : u(z) < r\}$
is compact and contained in $U$. Only the values of $u$ on $U$ enter.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.4, Proposition 2.4.3(ii), p. 81;
Exercise 2.4.8; Definition 2.4.8, pp. 83–84; §2.5, Definition 2.5.3, p. 92, and
p. 90)][lebl2026scv] (not read; unverified). -/
def IsHartogsPseudoconvex {n : ℕ} (U : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ IsConnected U ∧ ∃ u : (Fin n → ℂ) → ℝ, IsPlurisubharmonic u U ∧
    ∀ r : ℝ, IsCompact (closure {z ∈ U | u z < r}) ∧ closure {z ∈ U | u z < r} ⊆ U

end MathlibExt.SeveralComplexVariables
