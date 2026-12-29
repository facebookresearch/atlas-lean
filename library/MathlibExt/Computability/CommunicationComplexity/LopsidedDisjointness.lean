/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Prod

/-!
# Lopsided set disjointness

In lopsided set disjointness Alice holds a small set and Bob an arbitrary set of a product
universe $[N] \times [B]$, and they must decide whether the two sets are disjoint. In its blocked
restriction Alice's set meets every block $\{i\} \times [B]$ in exactly one element.

## Conventions

* The universe $[N] \times [B]$ is `Fin N × Fin B`, and the value $1$ of a communication problem
  is `true`, as for the Boolean functions of
  `MathlibExt.Computability.CommunicationComplexity.Protocol.Computes`.
* Alice's inputs are the sets of exactly $N$ elements, as a subtype of
  `Finset (Fin N × Fin B)`; Bob's inputs are all of `Finset (Fin N × Fin B)`.
* Alice's inputs to the blocked restriction are those that meet every block in exactly one
  element, and the blocked problem takes the value of `lopsidedDisjointness N B` on them.
* Neither definition needs $N, B \ge 1$.

Related declarations: `MathlibExt.Computability.CommunicationComplexity.disjFn`,
`MathlibExt.Computability.CommunicationComplexity.blocked_disjointness_tradeoff` and
`MathlibExt.Computability.CommunicationComplexity.bounded_disjointness_rank`.

## References

* [M. Pătraşcu, *Unifying the Landscape of Cell-Probe Lower
  Bounds*][patrascu2011unifying] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Lopsided set disjointness.** For $N, B \in \mathbb{N}$, lopsided set disjointness
$\mathrm{LSD}_{N,B}$ gives Alice a set $S$ of exactly $N$ elements of the universe
$[N] \times [B]$ and Bob an arbitrary set $T \subseteq [N] \times [B]$, and has value $1$ if
$S \cap T = \emptyset$ and $0$ otherwise. The definition does not need $N, B \ge 1$.

Source: [M. Pătraşcu, *Unifying the Landscape of Cell-Probe Lower Bounds* (Section 1.2) (not read;
unverified)][patrascu2011unifying]. -/
def lopsidedDisjointness (N B : ℕ) (S : {S : Finset (Fin N × Fin B) // S.card = N})
    (T : Finset (Fin N × Fin B)) : Bool :=
  decide (Disjoint S.1 T)

/-- **Blocked lopsided set disjointness.** For $N, B \in \mathbb{N}$, blocked
$\mathrm{LSD}_{N,B}$ is the restriction of lopsided set disjointness $\mathrm{LSD}_{N,B}$ that
splits the universe $[N] \times [B]$ into the $N$ blocks $\{i\} \times [B]$ and promises that
Alice's set $S$ contains exactly one element of every block. Alice holds such a set $S$ of exactly
$N$ elements, Bob holds an arbitrary set $T \subseteq [N] \times [B]$, and the value is that of
$\mathrm{LSD}_{N,B}$ at $(S, T)$. The definition does not need $N, B \ge 1$.

Source: [M. Pătraşcu, *Unifying the Landscape of Cell-Probe Lower Bounds* (Section 3) (not read;
unverified)][patrascu2011unifying]. -/
def blockedLopsidedDisjointness (N B : ℕ)
    (S : {S : {S : Finset (Fin N × Fin B) // S.card = N} //
      ∀ i : Fin N, (S.1.filter fun p => p.1 = i).card = 1})
    (T : Finset (Fin N × Fin B)) : Bool :=
  lopsidedDisjointness N B S.1 T

end MathlibExt.Computability.CommunicationComplexity
