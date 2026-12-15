# A stunted classifying space is partially type n

Fix a prime $p$ and an integer $n>0$. Let $B=B(\mathbb Z/(p))$ be the classifying space of the [cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order $p$, with its CW structure having exactly one cell in each positive dimension. Write $B^k$ for its $k$-skeleton and $B_j^k=B^k/B^{j-1}$ for the subquotient with bottom cell in dimension $j$ and top cell in dimension $k$, where $1\le j\le k$. Then $B_2^{2p^n}$ is [partially type $n$](partially-type-n.md).

## Depends on

- [Partially type n](partially-type-n.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Partially type n](partially-type-n.md)

## Expansion

- Prove that $B\mathbb Z/(p)$ has a CW structure with exactly one cell in each positive dimension (used without proof in Ravenel, proof of Lemma 6.2.6).
- Prove that for odd $p$, $H^*(B\mathbb Z/(p);\mathbb F_p)=\mathbb F_p[x]\otimes E(y)$ with $|x|=2$ and $|y|=1$ (used without proof in Ravenel, proof of Lemma 6.2.6).
- Prove that for a finite spectrum $X$ there is an Atiyah–Hirzebruch spectral sequence converging to $K(n)^*(X)$ whose first possibly nontrivial differential is induced by $Q_n$ (used without proof in Ravenel, proof of Lemma 6.2.6, citing Theorem A.3.7).
- Prove that $B_2^{2p^n}$ is partially type $n$ when $p=2$ (stated without proof in Ravenel, Lemma 6.2.6).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Lemma 6.2.6 and its proof.
