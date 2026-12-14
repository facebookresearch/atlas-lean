# Scalarization of the M-estimation auxiliary optimization

Consider the vector auxiliary optimization of the [normalized comparison problems](m-estimation-normalized-comparison-problems.md) and the four-variable scalar auxiliary optimization of the [scalar comparison programs](m-estimation-scalar-comparison-programs.md), with the same $K_\alpha,K_\beta>0$ and the same $g,h,z,x_0,\mathcal L,f,\lambda$.

Lemma A.4 states:

(i) The two optimizations have the same optimal cost.

(ii) The scalar objective is continuous on its domain, jointly convex in $(\alpha,\tau_g)$, and jointly concave in $(\beta,\tau_h)$.

(iii) Interchanging the order of infimum and supremum in the scalar auxiliary optimization does not change its optimal cost.

The stated scalar domain is $0\le\alpha\le K_\alpha$, $0\le\beta\le K_\beta$, $\tau_g>0$, and $\tau_h>0$, including $\alpha=0$ and $\beta=0$.

## Depends on

- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md): vector auxiliary optimization.
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md): four-variable scalar auxiliary optimization and its domain.
- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md): vector Moreau envelopes.

## Proof depends on

- Appendix A, Scalarization, reduction over vector directions and proof of Lemma A.4.

## Expansion

Retain the proof of Lemma A.4, including all steps in optimizing vector directions, the regularizer's conjugate representation, and interchange of infimum and supremum. Resolve the scalar objective's $\alpha=0$ sign and its $\beta=0$ envelope convention before the equality, continuity, and convexity–concavity claims have fully defined endpoint statements.

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720). Appendix A, Scalarization, Lemma A.4 (i)–(iii). Numbering follows the arXiv copy 1601.06233, v1.
