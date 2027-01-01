# Residual law and moments for one Neyman–Scott group

For one group of $T\ge 2$ independent $N(\alpha_i,\sigma^2)$ observations in the Neyman–Scott model, let $\alpha_i\in\mathbb R$ and $\sigma^2>0$. With $\bar Y_i$ the group average, set $Q_i=\sum_{t=1}^T(Y_{it}-\bar Y_i)^2$. For the given group mean,

$$
\frac{Q_i}{\sigma^2}\sim\chi^2_{T-1},\qquad
\mathbb E[Q_i]=(T-1)\sigma^2,\qquad
\mathbb E[Q_i^2]=(T^2-1)\sigma^4.
$$

## Depends on

- [Gaussian groups with incidental means](gaussian-group-model.md)
- [Chi-square distribution](../../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Cochran's theorem, projection form](../../../../linear-models-multivariate/cochran-s-theorem/std-gaussian-map-norm-sq-star-projection.md)
- [Real moments of the gamma law](../../../../distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/integral-rpow-gamma-measure.md): the chi-square law with $T-1$ degrees of freedom is the gamma law with shape $(T-1)/2$ and rate $1/2$; take $p=1,2$.

## Related results

- [Chi-square law of the within-group sum of squares](../../../../linear-models-multivariate/cochran-s-theorem/analysis-of-variance/has-law-sum-sq-within-div.md)

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=17), Journal of Econometrics 235(2) (2023), 1215–1238, Appendix B.1, (B.4)–(B.5), p. 1230, including the projection off the constant vector.
