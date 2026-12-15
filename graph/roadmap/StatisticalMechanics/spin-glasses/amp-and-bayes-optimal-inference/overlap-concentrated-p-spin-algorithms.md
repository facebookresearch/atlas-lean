# Overlap-concentrated p-spin algorithms

Let $H_N$ be a mixed even $p$-spin Hamiltonian. A measurable algorithm $\mathcal A_N$ takes $H_N$ to $B_N$ in the spherical setting or to $C_N$ in the Ising setting.

For $\lambda>0$ and $\nu\ge0$, the algorithm is *$(\lambda,\nu)$ overlap concentrated* if, for every $r\in[0,1]$ and every pair of $r$-correlated Hamiltonians $H_N^{(1)},H_N^{(2)}$,

$$
\mathbb P\!\left(
\left|R\!\left(\mathcal A_N(H_N^{(1)}),\mathcal A_N(H_N^{(2)})\right)
-
\mathbb E R\!\left(\mathcal A_N(H_N^{(1)}),\mathcal A_N(H_N^{(2)})\right)
\right|\ge\lambda
\right)
\le\nu.
$$

Keep the Gaussian disorder coordinates as labels on the input. For two such inputs $g=(g_j)_j$ and $g'=(g'_j)_j$, use the normalized extended $\ell^2$ distance, allowing $+\infty$ when their difference is not square summable. The output has the normalized Euclidean norm:

$$
d_N(g,g')=\frac1{\sqrt N}\left(\sum_j|g_j-g'_j|^2\right)^{1/2},
\qquad
\|x\|_N=\frac1{\sqrt N}\|x\|_2.
$$

## Depends on

- [Mixed even p-spin Hamiltonians and correlated copies](mixed-even-p-spin-hamiltonians-and-correlated-copies.md): the Hamiltonian space, output sets, normalized overlap, and correlated copies

## Proof depends on

None.

## Sources

- B. Huang and M. Sellke, "Tight Lipschitz hardness for optimizing mean field spin glasses", arXiv:2110.07847v2, Definition 2.1 and Eqs. (8.1)–(8.2), pp. 11 and 68, [arXiv:2110.07847](https://arxiv.org/abs/2110.07847); published in *Communications on Pure and Applied Mathematics* 78 (2025), 60–119, [doi:10.1002/cpa.22222](https://doi.org/10.1002/cpa.22222).
