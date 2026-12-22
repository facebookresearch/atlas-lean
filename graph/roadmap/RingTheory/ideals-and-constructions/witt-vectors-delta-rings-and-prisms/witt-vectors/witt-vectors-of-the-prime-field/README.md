# Witt vectors of the prime field and the p-adic integers

For every prime $p$, the ring $W(\mathbb F_p)$ of infinite $p$-typical Witt vectors over the field with $p$ elements is isomorphic, as a ring, to the ring $\mathbb Z_p$ of $p$-adic integers. The isomorphism sends a Witt vector to the $p$-adic integer given by its compatible residues modulo all powers $p^n$.

## Idea

The entries of a Witt vector over $\mathbb F_p$ belong to a field of characteristic $p$, but addition in a length-$n$ Witt ring has carries: its identity has additive order $p^n$. Finite Witt vectors therefore provide a ring model for residues modulo $p^n$. The models match as the length varies, and their limit is the ring of $p$-adic integers.

## Statements

- [The prime-field Witt ring is the ring of p-adic integers](infinite-comparison.md)
- [Characteristic of a finite Witt ring over the prime field](characteristic-at-finite-length.md)
- [Residues modulo a prime power as finite Witt vectors](finite-comparison.md)
- [The finite Witt comparisons commute with shortening](shortening-and-reduction.md)
- [The residue of an infinite Witt vector modulo a prime power](finite-residues.md): used to build the forward map.
- [Residues of an infinite Witt vector agree on reduction](compatibility-of-residues.md): the compatibility that defines the forward map.

## In Mathlib

- Compatible maps into the finite Witt rings give a map into the infinite Witt ring: [WittVector.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L436 "WittVector.lift"), unique by [WittVector.lift_unique](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L457 "WittVector.lift_unique").
- Every finite Witt vector is the truncation of an infinite one: [WittVector.truncate_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L296 "WittVector.truncate_surjective").
- Frobenius after Verschiebung multiplies by the prime: [WittVector.frobenius_verschiebung](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean#L43 "WittVector.frobenius_verschiebung").

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for the characteristic and the finite and infinite comparisons; §6.2, p. 12, for the compatible residue maps and construction of the inverse isomorphisms.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [finite comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L61-L96) and [passage to the p-adic integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L137-L205).
