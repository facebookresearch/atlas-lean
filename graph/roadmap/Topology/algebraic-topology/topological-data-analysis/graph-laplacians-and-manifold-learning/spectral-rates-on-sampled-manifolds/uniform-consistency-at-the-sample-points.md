# Uniform consistency of the epsilon graph at the sample points

Use the manifold, sampling law, kernel and operators of the epsilon graph comparison, with sufficiently small $\varepsilon>0$ satisfying $2\varepsilon<\min\{1,i_0,K^{-1/2},R/2\}$. For fixed $f\in C^3(M)$ and $\varepsilon\le t\le\varepsilon^{-1}$,

$$
\mathbb P\left(\max_{1\le i\le n}|L_\varepsilon f(X_i)-\sigma\Delta_p f(X_i)|\ge C_f t\right)\le 2n\exp(-ct^2n\varepsilon^{m+2}).
$$

The graph operator acts on the restriction of $f$. Here $c,C_f>0$ are independent of $n,t$ and the bandwidth; $C_f$ uses bounds on the local $C^3$ norms and Lipschitz constants of $f$.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md)

## Proof depends on

None.

## Expansion

Separate the Bernstein estimate about the nonlocal operator from its order-$\varepsilon$ Taylor remainder in exponential coordinates. Include the error from replacing an ambient ball by a geodesic ball.

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=17), Theorem 3.3, (3.11), and Lemmas 3.4–3.5, pp. 17–18, using Lemma 3.1, p. 16.
