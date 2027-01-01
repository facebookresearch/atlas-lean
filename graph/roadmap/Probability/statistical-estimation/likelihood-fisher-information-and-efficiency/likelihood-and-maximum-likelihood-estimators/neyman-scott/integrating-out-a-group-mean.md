# Integrating out a Gaussian group mean

For $T\ge 2$ real observations $y_{it}$ in a Neyman–Scott group $i$, write $\bar y_i$ for their average and $Q_i=\sum_{t=1}^T(y_{it}-\bar y_i)^2$. For variance $v>0$, integrating the likelihood $L_i(a,v)$ over the group mean $a$ with unit weight gives

$$
\int_{\mathbb R} L_i(a,v)\,da
=\frac{1}{\sqrt T}(2\pi v)^{-(T-1)/2}\exp\!\left(-\frac{Q_i}{2v}\right).
$$

## Remarks

The source's claims beyond the statement above. Schumann, Severini and Tripathi, Remark 6.1(ii), identify this integrated likelihood with the conditional likelihood in the Neyman–Scott model.

## Depends on

- [Gaussian groups with incidental means](gaussian-group-model.md)

## Proof depends on

- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): after writing $\sum_t(y_{it}-a)^2=Q_i+T(\bar y_i-a)^2$, integrate $\exp(-T(a-\bar y_i)^2/(2v))$ over $a$.

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=18), Journal of Econometrics 235(2) (2023), 1215–1238, Appendix B.2, display before (B.10), p. 1231, for the integral; Remarks 5.1 and 6.1(ii), pp. 1219 and 1221, for conditioning.
