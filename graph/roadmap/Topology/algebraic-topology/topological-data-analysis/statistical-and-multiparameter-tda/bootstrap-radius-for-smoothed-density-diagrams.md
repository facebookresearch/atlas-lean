# Bootstrap radius for smoothed density diagrams

Use the [smoothed density and its bootstrap quantile](smoothed-density-and-bootstrap-quantile.md) with independent observations from a law $P$ with density supported on $X=[-C,C]^D$, $C>0$. Keep $h>0$ and $0<\alpha<1$ fixed as $n$ grows. Use the smooth symmetric kernel of Fasy et al., §4.4, satisfying the Giné and Guillou kernel conditions invoked there, Lipschitz and with maximum $K(0)$.

Write $D_h,\widehat D_h$ for the persistence diagrams of the upper level sets on $X$ of $p_h,\widehat p_h$ respectively, in the same degree over a field. Use decreasing thresholds, or equivalently sublevel sets of the negatives. The fixed-bandwidth bootstrap bound for bottleneck distance is

$$\Pr\left\{d_B(\widehat D_h,D_h)>\frac{Z_\alpha}{\sqrt{nh^D}}\right\}\le\Pr\left\{\sqrt{nh^D}\,\|\widehat p_h-p_h\|_{\infty,X}>Z_\alpha\right\}=\alpha+O(n^{-1/2}).$$

## Depends on

- [Smoothed density and its bootstrap quantile](smoothed-density-and-bootstrap-quantile.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)

## Proof depends on

- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)
- [Empirical Process](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/empirical-process.md)

## Expansion

Make the empirical process hypotheses on the kernel class explicit. Supply the fixed-bandwidth bootstrap approximation and check the nondegeneracy and quantile regularity needed for the stated error rate. Keep the conditional quantile distinct from its finite Monte Carlo approximation.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, kernel assumptions before (23), p. 14, §4.4, (26)–(27), p. 15, (29)–(30) and the assumptions of Lemma 9, p. 17, (37) and Theorem 12, pp. 18–19.
