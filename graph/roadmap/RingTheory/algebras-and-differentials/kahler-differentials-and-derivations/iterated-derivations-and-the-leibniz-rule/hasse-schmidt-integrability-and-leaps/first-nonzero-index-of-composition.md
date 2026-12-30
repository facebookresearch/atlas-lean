# Composition cannot lower the minimum first nonzero index

Let $k$ be a commutative ring with identity and $A$ a commutative $k$-algebra with identity. Let $D$ and $E$ be Hasse–Schmidt derivations of $A$ over $k$ of the same length $m$, where $m$ is a positive integer or $\infty$. Write $D\circ E$ for their product under the Hasse–Schmidt group law and $\ell$ for the first nonzero positive index, with value $\infty$ when all positive coefficients vanish. Then

$$\ell(D\circ E)\ge\min\{\ell(D),\ell(E)\}.$$

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md), for the families being composed.
- [Series maps and the group law for higher derivations](composition.md), for $D\circ E$.
- [The first nonzero positive index of a Hasse–Schmidt derivation](first-nonzero-coefficient-index.md), for $\ell$ and its infinity convention.

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md), for the coefficient formula for composition.
- [The first nonzero positive index of a Hasse–Schmidt derivation](first-nonzero-coefficient-index.md), for vanishing below the first nonzero positive index.

## Proof

Put $r=\min\{\ell(D),\ell(E)\}$. For every positive integer $n\le m$ with $n<r$, the group law gives

$$(D\circ E)_n=\sum_{\substack{i,j\ge0\\i+j=n}}D_i\circ E_j,$$

where the sum runs over nonnegative integers $i,j$. In every summand, at least one of $i$ and $j$ is positive. If $i>0$, then $i\le n<\ell(D)$ and $D_i=0$. If $j>0$, then $j\le n<\ell(E)$ and $E_j=0$. Each composition is therefore zero, since the coefficient maps are linear. This proves the inequality when $r$ is finite. If $r=\infty$, the same argument applies at every allowed positive index, so $\ell(D\circ E)=\infty$.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (2019), §1, composition formula following Definition 1.1, p. 2, and Lemma 1.7, p. 3. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
