# Eigenvector comparison theorem

Say that a generalized Wigner ensemble satisfies the **level repulsion estimate** at an energy $E$ with $\gamma_k\le E\le\gamma_{k+1}$, the $\gamma_k$ being the [classical semicircle quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), when there is $\alpha_0>0$ such that for every $0<\alpha<\alpha_0$ there is $\delta>0$ with

$$\mathbb P\Bigl(\bigl|\{j:\lambda_j\in[E-N^{-2/3-\alpha}\hat k^{-1/3},\,E+N^{-2/3-\alpha}\hat k^{-1/3}]\}\bigr|\ge2\Bigr)\le N^{-\alpha-\delta},$$

where $\hat k=\min(k,N-k+1)$; it satisfies it **uniformly** when this holds for every $E\in(-2,2)$.

Let $H^v$ and $H^w$ be generalized Wigner ensembles, with $H^v$ satisfying the level repulsion estimate uniformly. Suppose their first three off-diagonal moments agree, $\mathbb E_v(h_{ij}^3)=\mathbb E_w(h_{ij}^3)$ for $i\ne j$, their first two diagonal moments agree, $\mathbb E_v(h_{ii}^2)=\mathbb E_w(h_{ii}^2)$, and their fourth off-diagonal moments agree up to $|\mathbb E_v(h_{ij}^4)-\mathbb E_w(h_{ij}^4)|\le N^{-2-a}$ for some $a>0$. Then there is $\varepsilon>0$, depending on $a$, such that for every integer $k$, all unit vectors $\mathbf q$ and all indices $1\le j_1,\dots,j_k\le N$,

$$(\mathbb E_v-\mathbb E_w)\,\Theta\bigl(N\langle\mathbf q,\mathbf u_{j_1}\rangle^2,\dots,N\langle\mathbf q,\mathbf u_{j_k}\rangle^2\bigr)=O(N^{-\varepsilon}),$$

for every smooth $\Theta$ with $|\partial^m\Theta(x)|\le C(1+|x|)^C$ for all multi-indices $|m|\le5$.

The source presents this as a slight extension of Knowles and Yin's eigenvector comparison theorem, obtained by replacing the local semicircle law of that proof with the isotropic one, and does not repeat the proof.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md), in the isotropic form for $\langle\mathbf q,G(z)\mathbf q\rangle$.
- The level repulsion estimate of the ensemble it is applied to, which this graph has no page for. The source assumes it uniformly here, while noting that for the Gaussian-divisible ensembles of its application it is available only on the index set $\mathbb T_N$ of the node's statement, the edge range from Bourgade, Erdős and Yau and the bulk range from Erdős and Yau, the intermediate regime not having been written out.

## Expansion

Break the proof down: state Knowles and Yin's comparison theorem, the isotropic Green function comparison that replaces its input, and the passage from resolvent entries at a small imaginary part to the eigenvector overlaps.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278 (received 10 January 2016, accepted 19 January 2016), [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §5, Definition 5.1 and Theorem 5.2 with the paragraph before it. The published version's numbering and text were not checked.
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, *Probability Theory and Related Fields* 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10, as the result the source extends; not read here.
