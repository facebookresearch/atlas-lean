# Le Cam divergence gives the two-point quadratic Bayes risk

Choose two parameter values $u,v$ in a real inner product space with equal prior weights.
Their observation laws $p,q$ are on one finite alphabet. With squared-norm loss, the posterior
mean attains the minimum average risk $\|u-v\|^2(1-L)/4$, where
$L=\frac12\sum_x (p_x-q_x)^2/(p_x+q_x)$ and a common zero contributes zero. This minimum is
at least $\|u-v\|^2(1-\mathrm{TV}(p,q))/4$. Values of the estimator at impossible observations
do not affect the risk.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §31.1, Remark 31.1, p. 595, and (7.7), p. 117. For Euclidean parameters the remark gives the posterior mean, its two-point quadratic Bayes risk and the total variation lower bound. Here these formulas are proved for finite observations and parameters in any real inner product space. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
