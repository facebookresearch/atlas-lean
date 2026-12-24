# Exact quadratic risk of empirical frequencies and square-root smoothing

Take $n>0$ and a real vector $p$ summing to $1$ on $k>0$ categories. Under the sum of squared
coordinate errors, empirical frequencies have expected loss $(1-\sum_i p_i^2)/n$, at most
$(1-1/k)/n$. Instead add $\sqrt n/k$ to each count and divide by $n+\sqrt n$. The resulting
law has the same risk $(1-1/k)/(1+\sqrt n)^2$ for every source law, including those with zero
probabilities.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §29.4, proof of Theorem 29.5, p. 583, for the exact empirical risk and its upper bound. The remark on p. 584 states the finite minimax value; Exercise VI.7(h), (VI.14), p. 664, asks for its attainment by additive smoothing. The constant risk of the smoothed estimator at every law is computed here; no minimax lower bound is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
