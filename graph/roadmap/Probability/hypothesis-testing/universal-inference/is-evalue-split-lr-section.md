# Conditional validity of the split likelihood ratio

Let $p_\theta$ be nonnegative functions
(total mass at most $1$, not necessarily normalized) with respect to a reference measure on the
inference-split space, the data split as $z = (D_0, D_1)$ with $D_0$ the inference split and $D_1$
the estimation split, $\hat\theta_1(D_1)$ any estimator fitted on $D_1$. For a denominator $L$,
write $T_L(z) = p_{\hat\theta_1(D_1)}(D_0)/L(D_0)$ for the split likelihood ratio, set to $0$ where
$L(D_0) = 0$ and assumed measurable. If $L \ge p_{\theta^*}$ pointwise and $p_{\theta^*}$ is
measurable, then for every fixed estimation split $D_1$, $D_0 \mapsto T_L(D_0, D_1)$ is an e-value
under $P_{\theta^*}$.

## Sources

- Wasserman, Ramdas and Balakrishnan (2020), proof of Theorem 1, eq. (6), for the true-density denominator; here the denominator may be any pointwise majorant of the true density.
