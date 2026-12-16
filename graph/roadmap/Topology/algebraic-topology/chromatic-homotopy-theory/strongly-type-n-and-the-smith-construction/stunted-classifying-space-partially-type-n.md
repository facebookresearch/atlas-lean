# A stunted classifying space is partially type n

Fix a prime $p$ and an integer $n>0$. Let $B=B(\mathbb Z/(p))$ be the classifying space of the [cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order $p$, with its CW structure having exactly one cell in each positive dimension. Write $B^k$ for its $k$-skeleton and $B_j^k=B^k/B^{j-1}$ for the subquotient with bottom cell in dimension $j$ and top cell in dimension $k$, where $1\le j\le k$. Then $B_2^{2p^n}$ is [partially type $n$](partially-type-n.md).

## Depends on

- [Partially type n](partially-type-n.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)

## Proof depends on

- [Partially type n](partially-type-n.md)

## Expansion

- Prove that $B\mathbb Z/(p)$ has a CW structure with exactly one cell in each positive dimension (stated without proof in Ravenel, 1992, Lemma 6.2.6).
- Prove that for odd $p$, $H^*(B\mathbb Z/(p);\mathbb F_p)=\mathbb F_p[x]\otimes E(y)$ with $|x|=2$ and $|y|=1$ (used without proof in Ravenel, 1992, proof of Lemma 6.2.6).
- Prove that for a finite spectrum $X$ there is an Atiyah–Hirzebruch spectral sequence converging to $K(n)^*(X)$ with $E_2^{s,t}=H^s(X;K(n)^t(\mathrm{pt}))$ (stated without proof in Ravenel, 1992, Theorem A.3.7(b)).
- Prove that in this spectral sequence the first possibly nontrivial differential is induced by $Q_n$ (stated without proof in Ravenel, 1992, Section 6.2, after Definition 6.2.3).
- Prove that $Q_n$ acts trivially on $H^*(X;\mathbb F_p)$ and the dimension of $H^*(X;\mathbb F_p)$ equals the rank of $K(n)^*(X)$ over $K(n)^*$ for every finite spectrum $X$ whose top and bottom cells differ in dimension by at most $2p^n-2$ (stated without proof in Ravenel, 1992, Section 6.2, after Theorem 6.2.4).
- Prove that at $p=2$ each $P_t^0$ with $1\le t\le n$ acts nontrivially on $H^*(B_2^{2^{n+1}};\mathbb F_2)$ (stated without proof in Ravenel, 1992, Lemma 6.2.6).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Lemma 6.2.6 and its proof.
