# The Max-Cut gap ratio over negative correlations

**Lemma (Khot, Kindler, Mossel and O'Donnell, Section 4).** Let $\alpha_{\mathrm{GW}}$ be the infimum of $2\arccos(\rho)/(\pi(1-\rho))$ over real $\rho$ with $-1\le\rho<1$. Restricting to strictly negative correlations in the open interval $(-1,0)$ gives the same infimum:

$$
\inf_{-1<\rho<0}\frac{\arccos(\rho)/\pi}{(1-\rho)/2}=\alpha_{\mathrm{GW}}.
$$

In Theorem 1 of the same paper, the denominator is the completeness threshold and the numerator is the soundness threshold before the additive error is included.

## Depends on

- [The Goemans–Williamson constant](../../../ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/gw-constant.md)

## Sources

- S. Khot, G. Kindler, E. Mossel and R. O'Donnell, *Optimal inapproximability results for MAX-CUT and other 2-variable CSPs?*, SIAM Journal on Computing 37 (2007), 319–357. In the [authors' copy](https://cs.nyu.edu/~khot/papers/maxcut.pdf), see the display ending the Long Code test discussion in Section 4, just before Section 4.1 (p. 7), for the ratio identity and Section 6.1, Theorem 1 (p. 11), for the two thresholds.
