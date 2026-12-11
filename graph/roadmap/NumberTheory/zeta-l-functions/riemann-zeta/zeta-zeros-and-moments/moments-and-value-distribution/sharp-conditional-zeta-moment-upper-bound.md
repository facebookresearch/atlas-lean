# Sharp conditional upper bound for moments of zeta on the critical line

Assuming the Riemann hypothesis, the $2k$-th critical-line moment of the Riemann zeta function satisfies the sharp upper bound $\int_T^{2T} |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt \ll_k T (\log T)^{k^2}$ for every real $k > 0$, removing the $(\log T)^\varepsilon$ loss.

Assume the Riemann hypothesis. Then for every real number $k > 0$, there exist constants $C_k > 0$ and $T_0(k) \ge 2$ such that for all real $T \ge T_0(k)$,

$$
\int_T^{2T} \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k} dt \le C_k\, T (\log T)^{k^2}.
$$

Together with the unconditional sharp lower bound $\int_T^{2T} |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt \gg_k T (\log T)^{k^2}$ for every real $k > 0$ (Heap and Soundararajan 2022, Theorem 1), this determines the exact order of magnitude of $\int_T^{2T} |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt$ under RH for every real $k > 0$.

## Proof sketch

This is the unshifted specialization $m = 1$, $\alpha_1 = 0$, $\beta_1 = k$ of Curran's refereed shifted-moment upper bound under RH ([Curran's bound for shifted moments of the zeta function under the Riemann hypothesis](../../moments-and-subconvexity-of-the-zeta-function/shifted-moment-bound-holds.md)), which decomposes the Dirichlet polynomial over primes across rapidly growing scales and bounds the exponential of each block following Heap, Radziwiłł, and Soundararajan (building on Harper's multiscale prime-splitting framework).

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)
- [Curran's bound for shifted moments of the zeta function under the Riemann hypothesis](../../moments-and-subconvexity-of-the-zeta-function/shifted-moment-bound-holds.md)

## Sources

- M. J. Curran, *Correlations of the Riemann zeta function*, [Mathematika 70 (2024), no. 4, e12268](https://doi.org/10.1112/mtk.12268), Theorem 1.1 (specialized to $m = 1$, $\alpha_1 = 0$, $\beta_1 = k$).
- A. J. Harper, *The Riemann zeta function in short intervals (after Najnudel, and Arguin, Belius, Bourgade, Radziwiłł, and Soundararajan)*, Séminaire Bourbaki no. 1161, [Astérisque 422 (2020), 391–414](https://doi.org/10.24033/ast.1140); original multiscale-splitting method in A. J. Harper, *Sharp conditional bounds for moments of the Riemann zeta function*, [arXiv:1305.4618v1](https://arxiv.org/abs/1305.4618v1) (2013), Theorem 1.
- W. Heap and K. Soundararajan, *Lower bounds for moments of zeta and $L$-functions revisited*, [Mathematika 68 (2022), no. 1, 1–14](https://doi.org/10.1112/mtk.12115), Theorem 1.
