# Eigenvector comparison theorem, as a statement

Let $H^v$ and $H^w$ be generalized Wigner ensembles, with $H^v$ satisfying the level repulsion estimate uniformly. Suppose their first three off-diagonal moments agree, $\mathbb E_v(h_{ij}^3)=\mathbb E_w(h_{ij}^3)$ for $i\ne j$, their first two diagonal moments agree, $\mathbb E_v(h_{ii}^2)=\mathbb E_w(h_{ii}^2)$, and their fourth off-diagonal moments agree up to $|\mathbb E_v(h_{ij}^4)-\mathbb E_w(h_{ij}^4)|\le N^{-2-a}$ for some $a>0$. Then there is $\varepsilon>0$, depending on $a$, such that for every integer $k$, all unit vectors and all indices $1\le j_1,\dots,j_k\le N$,

$$(\mathbb E_v-\mathbb E_w)\,\Theta\bigl(N\langle\mathbf q,\mathbf u_{j_1}\rangle^2,\dots,N\langle\mathbf q,\mathbf u_{j_k}\rangle^2\bigr)=O(N^{-\varepsilon}),$$

for every smooth $\Theta$ with $|\partial^m\Theta(x)|\le C(1+|x|)^C$ for all multi-indices $|m|\le5$.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md), in the isotropic form for $\langle\mathbf q,G(z)\mathbf q\rangle$.
- The level repulsion estimate assumed of $H^v$, and the resolvent representation of eigenvector overlaps that turns it into the comparison above; this graph has no pages for either.

## Expansion

Break the proof down: state the level repulsion estimate used, the isotropic Green function comparison, and the passage from resolvent entries at a small imaginary part to the eigenvector overlaps.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §5, Theorem 5.2, the Eigenvector Comparison Theorem, and §5.2. The published version's numbering and text were not checked.
