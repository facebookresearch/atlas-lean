# Bootstrap radius for smoothed density diagrams

Use the [smoothed density and its bootstrap quantile](smoothed-density-and-bootstrap-quantile.md) for $n$ independent observations with common law supported on $X=[-C,C]^D$, $C>0$. Fix $h>0$ and $0<\alpha<1$ and take a Lipschitz radial density kernel. Write $D_h,\widehat D_h$ for the diagrams of the upper level sets of $p_h,\widehat p_h$ on $X$, in one degree over a field. Use sublevels of the negatives, which are continuous on the finite polyhedron $X$.

For $r_n=Z_\alpha/\sqrt{nh^D}$ the stability bound is

$$\Pr\{d_B(\widehat D_h,D_h)>r_n\}\le\Pr\{\|\widehat p_h-p_h\|_{\infty,X}>r_n\}.$$

In particular, **if** the right side has limit superior at most $\alpha$, then the closed bottleneck balls of radius $r_n$ have limiting lower coverage at least $1-\alpha$. Calibration of this bootstrap band is a separate, unresolved prerequisite here.

## Depends on

- [Smoothed density and its bootstrap quantile](smoothed-density-and-bootstrap-quantile.md)
- [Bottleneck distance for q-tame persistence modules](../persistence-stability-and-filtrations/interleaving-distance-and-isometry-theorem.md)

## Proof depends on

- [Finite rank between distinct sublevels](finite-rank-between-sublevels.md)
- [Sublevel-set persistence bottleneck stability](../persistence-stability-and-filtrations/sublevel-set-bottleneck-stability.md)

## Expansion

Identify conditions on the kernel class and the sampling law that give the required one-sided uniform band. Check the [empirical process](../../../../Probability/central-limit-theorems/donsker-conditions-under-uniform-bracketing-entr/empirical-process.md) approximation, including the behaviour at jumps or degenerate limits. Do not assume an exact exceedance probability or an error rate.

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4.4, (26)–(27), p. 15, (29)–(30), p. 17, and (37), p. 18, for the stability transfer and the conditional quantile only.
- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The structure and stability of persistence modules*](https://arxiv.org/pdf/1207.3674v3), arXiv:1207.3674v3 (2013), Theorem 2.22, p. 36, for q-tameness.
