# Residues of an infinite Witt vector agree on reduction

Let $p$ be prime and $0\le n\le m$. For a $p$-typical Witt vector $x$ over $\mathbb F_p$, write $q_j(x)\in\mathbb Z/p^j\mathbb Z$ for the residue obtained from its length-$j$ truncation. Reducing the residue at length $m$ modulo $p^n$ gives the residue taken directly at length $n$:

$$r_{m,n}\bigl(q_m(x)\bigr)=q_n(x).$$

Here $r_{m,n}$ is the usual quotient map from $\mathbb Z/p^m\mathbb Z$ to $\mathbb Z/p^n\mathbb Z$. The equality holds for every $x$, so it is an equality of ring homomorphisms defined on the infinite Witt ring.

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §6.2, p. 12, for the compatible family of residue maps.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.toZModPow_compat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Compare.lean#L142 "WittVector.toZModPow_compat").
