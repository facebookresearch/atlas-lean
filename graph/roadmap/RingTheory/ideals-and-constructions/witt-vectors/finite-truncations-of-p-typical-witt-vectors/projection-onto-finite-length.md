# Every finite Witt vector lifts to an infinite Witt vector

Let $p$ be prime, let $R$ be a commutative ring with identity, and let $n\geq 0$. Write $W(R)$ for the ring of infinite $p$-typical Witt vectors. The ring homomorphism

$$\pi_n:W(R)\longrightarrow W_n(R),\qquad (x_0,x_1,\ldots)\longmapsto (x_0,\ldots,x_{n-1})$$

is surjective. Surjectivity here asks for a preimage of each tuple, not a ring homomorphism in the reverse direction.

## Related results

- [The ring structure on a finite Witt vector](finite-witt-ring.md)
- [Restriction of big Witt vectors to fewer indices](https://github.com/facebookresearch/atlas-lean/blob/d4440e4a2e09701cea536557fc8198bc4063c02d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/big-witt-vectors/restriction.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Notation 4.1, p. 12, for the projections to nonempty finite truncations. The pinned result states surjectivity, including length zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.truncate_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L296 "WittVector.truncate_surjective").
