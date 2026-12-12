# Witt vectors of the prime field and the p-adic integers

The entries of a Witt vector over $\mathbb F_p$ belong to a field of characteristic $p$, but addition in a length-$n$ Witt ring has carries: its identity has additive order $p^n$. Finite Witt vectors therefore provide a ring model for residues modulo $p^n$. The models match as the length varies, and their limit is the ring of $p$-adic integers.

## Comparison at finite length

- [Characteristic of a finite Witt ring over the prime field](characteristic-at-finite-length.md)
- [Residues modulo a prime power as finite Witt vectors](finite-comparison.md)
- [The finite Witt comparisons commute with shortening](shortening-and-reduction.md)

## From residues to the infinite ring

- [The residue of an infinite Witt vector modulo a prime power](finite-residues.md)
- [Residues of an infinite Witt vector agree on reduction](compatibility-of-residues.md)
- [The prime-field Witt ring is the ring of p-adic integers](infinite-comparison.md)

## Related results

- [Compatible maps into the finite Witt rings determine a unique map](https://github.com/facebookresearch/atlas-lean/blob/a93f8de7f94e52fe9a49f766fe279af1357fe342/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/finite-truncations-of-p-typical-witt-vectors/compatible-maps-into-the-tower.md)
- [Frobenius after Verschiebung multiplies by the prime](https://github.com/facebookresearch/atlas-lean/blob/509f79c7a19c5fc8b2013eff716f0e29a1ccade2/graph/roadmap/RingTheory/ideals-and-constructions/frobenius-and-verschiebung-on-witt-vectors/frobenius-after-verschiebung.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for the characteristic and the finite and infinite comparisons; §6.2, p. 12, for the compatible residue maps and construction of the inverse isomorphisms.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [finite comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L61-L96) and [passage to the p-adic integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L137-L205).
