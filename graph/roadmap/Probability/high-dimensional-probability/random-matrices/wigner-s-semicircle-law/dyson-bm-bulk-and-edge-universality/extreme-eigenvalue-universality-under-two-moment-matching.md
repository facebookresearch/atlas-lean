# Extreme-eigenvalue universality under two-moment matching

Two generalized Wigner matrices whose entries have the same first two moments have, up to polynomially small errors in the argument and in the probability, the same distribution of the largest eigenvalue at the scale $N^{-2/3}$, and likewise for the smallest.

Let $H^{(v)}$ and $H^{(w)}$ be two $N \times N$ real symmetric or complex Hermitian generalized Wigner matrices with uniformly subexponentially decaying entries, with entries $N^{-1/2} v_{ij}$ and $N^{-1/2} w_{ij}$ respectively: the entries $v_{ij}, w_{ij}$ ($i \le j$) are independent, centered, of variances $N\sigma_{ij}^2$, with $\mathbb{P}(|v_{ij}| > x \sqrt{N}\sigma_{ij}) \le \vartheta^{-1}\exp(-x^{\vartheta})$ for all $x > 0$ and the same for $w_{ij}$, with a constant $\vartheta > 0$ independent of $N$, and such that for each of the two ensembles $\sum_{i=1}^N \sigma_{ij}^2 = 1$ for every $j$ and $C_1/N \le \sigma_{ij}^2 \le C_2/N$ for constants $C_1, C_2 > 0$ independent of $N$. Let $\mathbb{P}^{\mathbf{v}}, \mathbb{E}^{\mathbf{v}}$ and $\mathbb{P}^{\mathbf{w}}, \mathbb{E}^{\mathbf{w}}$ be the probability and expectation for the two ensembles, and let $\lambda_1 \le \dots \le \lambda_N$ denote the ordered eigenvalues. Suppose that the first two moments of $v_{ij}$ and $w_{ij}$ agree:

$$
\mathbb{E}^{\mathbf{v}}\, \bar{v}_{ij}^{\,l} v_{ij}^{\,u} = \mathbb{E}^{\mathbf{w}}\, \bar{w}_{ij}^{\,l} w_{ij}^{\,u}, \qquad 0 \le l + u \le 2.
$$

Then there are $\varepsilon > 0$ and $\delta > 0$, depending on $\vartheta$, such that for every real parameter $s$ (which may depend on $N$) and all $N \ge N_0$, with $N_0$ independent of $s$,

$$
\mathbb{P}^{\mathbf{v}}\bigl(N^{2/3}(\lambda_N - 2) \le s - N^{-\varepsilon}\bigr) - N^{-\delta} \le \mathbb{P}^{\mathbf{w}}\bigl(N^{2/3}(\lambda_N - 2) \le s\bigr) \le \mathbb{P}^{\mathbf{v}}\bigl(N^{2/3}(\lambda_N - 2) \le s + N^{-\varepsilon}\bigr) + N^{-\delta}.
$$

The analogous statement holds for the smallest eigenvalue $\lambda_1$.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](green-function-comparison-theorem.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Entrywise and averaged local semicircle law](../local-laws-and-rigidity/entrywise-and-averaged-local-semicircle-law.md)

## Sources

- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), no. 3, 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), Section 2, Theorem 2.4 (with Example 1: generalized Wigner matrices satisfy its Assumptions (A)–(C); numbering as in arXiv:1007.4652v7).
- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 5.2, Theorem 5.6 (numbering as in arXiv:1306.5728v2).
