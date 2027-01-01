# Profile likelihood for a Gaussian group mean

Fix $T\ge 2$ real observations $y_{i1},\ldots,y_{iT}$ in one group of the Neyman–Scott model. Let $\bar y_i$ be their average, $Q_i=\sum_{t=1}^T(y_{it}-\bar y_i)^2$, and $L_i(a,v)$ the group likelihood at mean $a$ and variance $v$.

For every $v>0$, the maximizing mean is $a=\bar y_i$. The profile log-likelihood per observation is

$$
\frac{1}{T}\max_{a\in\mathbb R}\log L_i(a,v)
=-\frac12\log(2\pi)-\frac12\log v-\frac{Q_i}{2Tv}.
$$

## Depends on

- [Gaussian groups with incidental means](gaussian-group-model.md)

## Proof depends on

- [The sample mean maximizes the normal likelihood with known variance](../sample-mean-is-the-normal-mean-mle.md)

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=17), Journal of Econometrics 235(2) (2023), 1215–1238, Appendix B.1, (B.1)–(B.2) and the intervening maximizer, p. 1230.
