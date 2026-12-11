# Finite-sample type I error control of the split likelihood-ratio test

Let $p_\theta$ be
nonnegative functions (total mass at most $1$, not necessarily normalized) with respect to a
reference measure on the inference-split space, the data split as $z = (D_0, D_1)$ with $D_0$ the
inference split and $D_1$ the estimation split, $\hat\theta_1(D_1)$ any estimator fitted on $D_1$,
and the joint law $P_{\theta^*} \otimes \nu$ with $\nu$ an arbitrary probability law of $D_1$ (and
the reference measure s-finite). Let $\hat\theta_0$ be a null maximum-likelihood estimator over
$\Theta_0$ on the inference split, $\theta^* \in \Theta_0$ with $p_{\theta^*}$ measurable, and
$T = p_{\hat\theta_1(D_1)}(D_0)/p_{\hat\theta_0(D_0)}(D_0)$ the split likelihood-ratio statistic,
set to $0$ where its denominator is $0$ and assumed measurable. Then for every $\alpha > 0$ the
rejection event $p_{\hat\theta_0(D_0)}(D_0) < \alpha\,p_{\hat\theta_1(D_1)}(D_0)$ has
$(P_{\theta^*} \otimes \nu)$-measure at most $\alpha$; it is $T > 1/\alpha$ where the null
likelihood is positive, and it counts a positive fitted likelihood over a zero null likelihood as a
rejection. This is a probability bound when $p_{\theta^*}$ has mass $1$.

## Sources

- Wasserman, Ramdas and Balakrishnan (2020), Theorem 3, give the type I bound for the split LRT in their sampling model. The statement here allows subdensities and an arbitrary independent estimation-split law.
