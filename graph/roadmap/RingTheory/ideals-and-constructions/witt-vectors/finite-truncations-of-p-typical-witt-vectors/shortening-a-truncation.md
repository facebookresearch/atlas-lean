# Shortening a finite Witt vector is surjective

Let $p$ be prime, $R$ a commutative ring with identity and $0\leq n\leq m$. The transition homomorphism $\rho_{n,m}:W_m(R)\to W_n(R)$ keeps the coordinates indexed by $0,\ldots,n-1$. It is onto: any prescribed vector at length $n$ is the truncation of a vector at length $m$.

## Related results

- [Every finite Witt vector lifts to an infinite Witt vector](projection-onto-finite-length.md)
- [Restriction of big Witt vectors to fewer indices](https://github.com/facebookresearch/atlas-lean/blob/d4440e4a2e09701cea536557fc8198bc4063c02d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/big-witt-vectors/restriction.md)

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (2014), Proposition 4.4(3), p. 13, for projections to smaller nonempty index sets. The pinned assertion is surjectivity for all lengths, including zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.truncate_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L363 "TruncatedWittVector.truncate_surjective").
