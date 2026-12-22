# The finite Witt comparisons commute with shortening

Fix a prime $p$ and integers $0\le n\le m$. Write $e_j:\mathbb Z/p^j\mathbb Z\to W_j(\mathbb F_p)$ for the finite comparison isomorphism, $r_{m,n}$ for ordinary reduction modulo $p^n$, and $t_{m,n}$ for the map on Witt vectors that retains their first $n$ coordinates. As ring homomorphisms from $\mathbb Z/p^m\mathbb Z$ to $W_n(\mathbb F_p)$,

$$t_{m,n}\circ e_m=e_n\circ r_{m,n}.$$

One can therefore compare first and shorten second, or reduce the residue class first and compare at the shorter length.

## Related results

- Shortening a finite Witt vector is surjective: [TruncatedWittVector.truncate_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean#L363 "TruncatedWittVector.truncate_surjective") in Mathlib.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for compatibility at any two lengths, and §6.2, p. 12, for the truncation and reduction square.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.commutes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L94 "TruncatedWittVector.commutes").
