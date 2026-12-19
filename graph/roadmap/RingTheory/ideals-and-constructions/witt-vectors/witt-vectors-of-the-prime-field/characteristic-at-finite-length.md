# Characteristic of a finite Witt ring over the prime field

Fix a prime $p$ and a nonnegative integer $n$. The ring $W_n(\mathbb F_p)$ of length-$n$, $p$-typical Witt vectors with entries in the field of $p$ elements has characteristic **$p^n$**. In other words, the natural multiple $a\cdot 1$ vanishes in this ring precisely when $p^n$ divides $a$.

The characteristic is the additive order of the identity in the Witt ring, not the characteristic of its coefficient field. For $n=0$ the ring has only the empty vector, so its characteristic is $1$.

## Related results

- Frobenius after Verschiebung multiplies by the prime: [WittVector.frobenius_verschiebung](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Identities.lean#L43 "WittVector.frobenius_verschiebung") in Mathlib.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.4, p. 4, for the characteristic of the finite Witt ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TruncatedWittVector.charP_zmod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L64 "TruncatedWittVector.charP_zmod").
