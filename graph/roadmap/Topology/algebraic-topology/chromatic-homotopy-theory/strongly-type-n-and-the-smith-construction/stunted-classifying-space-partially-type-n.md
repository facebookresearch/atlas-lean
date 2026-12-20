# A stunted classifying space is partially type n

Fix a prime $p$ and an integer $n>0$. Let $B=B(\mathbb Z/(p))$ be the classifying space of the [cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of order $p$, with its [CW structure](../../homotopy-theory/cw-complex.md) having exactly one cell in each positive dimension. Write $B^k$ for its $k$-skeleton and $B_j^k=B^k/B^{j-1}$ for the subquotient whose lowest cell has dimension $j$ and whose highest cell has dimension $k$, where $1\le j\le k$. Then $B_2^{2p^n}$ is [partially type $n$](partially-type-n.md).

## Depends on

- [Partially type n](partially-type-n.md)
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)

## Proof depends on

- [Partially type n](partially-type-n.md)
- [Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)
- [Morava K-theory](../morava-k-theory.md)
- [Finite spectra](../../stable-homotopy-theory/finite-spectra.md)
- [The mod-p Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md)

## Expansion

- Prove that for odd $p$, $H^*(B\mathbb Z/(p);\mathbb F_p)=\mathbb F_p[x]\otimes E(y)$ with $|x|=2$ and $|y|=1$ (stated without proof in Ravenel, 2026, proof of Lemma 6.2.6).
- Prove that for odd $p$, $H^*(B_2^{2p^n};\mathbb F_p)$ has a basis mapping injectively to $\{x^k:1\le k\le p^n\}\cup\{yx^k:1\le k\le p^n-1\}$, with the [Steenrod algebra](../../stable-homotopy-theory/steenrod-algebra-and-adams-spectral-sequence/steenrod-algebra.md) acting by $Q_i(x^k)=0$, $Q_i(yx^k)=x^{k+p^i}$, $P_t^0(x^k)=kx^{k+p^t-1}$ and $P_t^0(yx^k)=kyx^{k+p^t-1}$ (stated without proof in Ravenel, 2026, proof of Lemma 6.2.6).
- Prove that for a finite CW complex $X$ a spectral sequence with $E_2^{s,t}=H^s(X;K(n)^t(\mathrm{pt}))$ converges to [Morava $K$-cohomology](../morava-k-theory.md) $K(n)^*(X)$ ([Atiyah–Hirzebruch spectral sequence](../../spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)).
- Prove that in this spectral sequence the earliest differential that can be nonzero is given by $Q_n$ (stated without proof in Ravenel, 2026, Section 6.2, after Definition 6.2.3).
- Prove that for every [finite spectrum](../../stable-homotopy-theory/finite-spectra.md) $X$ whose top and bottom cells differ in dimension by at most $2p^n-2$, the dimension of $H^*(X;\mathbb F_p)$ over $\mathbb F_p$ equals the rank of $K(n)^*(X)$ over $K(n)^*$ (stated without proof in Ravenel, 2026, Section 6.2, after Theorem 6.2.4).
- Prove that $Q_n$ acts trivially on $H^*(X;\mathbb F_p)$ for every such $X$ (stated without proof in Ravenel, 2026, Section 6.2, after Theorem 6.2.4).
- Prove that at $p=2$, $B_2^{2^{n+1}}$ is partially type $n$ (stated without proof in Ravenel, 2026, Lemma 6.2.6, whose proof treats odd $p$ and leaves $p=2$ as an exercise).

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies 128, Princeton University Press, 1992, Lemma 6.2.6 and its proof (written for odd $p$; $p=2$ is left as an exercise); read in the author's posted copy of the book, revised October 2026 (PDF created 2026-11-17, SHA-256 0879fb4f1521db1780df1b1a52667ca942cdc76468b2ba5697c773f92ed639d5), whose numbering the locators follow.
