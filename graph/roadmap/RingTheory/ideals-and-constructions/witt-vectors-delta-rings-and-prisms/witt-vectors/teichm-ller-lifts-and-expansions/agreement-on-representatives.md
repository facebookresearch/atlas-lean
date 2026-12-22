# Agreement on representatives determines maps to a ring with nilpotent prime

Suppose $R$ is a perfect commutative ring with identity of characteristic a prime $p$, so that $a\mapsto a^p$ is bijective on $R$. Let $S$ be a commutative ring with identity in which $p\cdot 1_S$ is nilpotent. If two unital ring homomorphisms $f,g:W_p(R)\to S$ satisfy

$$
 f([a])=g([a])\qquad\text{for every }a\in R,
$$

where $[a]$ denotes the Teichmüller lift, then $f=g$. The assumption on $S$ is that some power of $p\cdot 1_S$ is zero; it is not necessary that $p\cdot 1_S$ itself vanish.

## Sources

- Joseph Rabinoff, [*The Theory of Witt Vectors*](https://arxiv.org/pdf/1409.7445v1), arXiv:1409.7445v1 (26 September 2014), Theorem 5.14 and its proof, pp. 20–21, for reconstruction from the lifted digits. Compare the uniqueness argument in Theorem 6.6, pp. 23–24, for continuous maps into a $p$-ring with a specified residue map. The arbitrary target with nilpotent $p$ and the hypothesis of agreement on representatives are those of the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [WittVector.eq_of_apply_teichmuller_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/TeichmullerSeries.lean#L117 "WittVector.eq_of_apply_teichmuller_eq").
