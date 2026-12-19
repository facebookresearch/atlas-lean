# Fourth-moment bound for super-Brownian test-function increments

**Lemma (Watanabe, proof of Theorem 3.1, p. 160, specialized to the heat-semigroup example on p. 161).** Let $d\ge 1$ be an integer, let $S=\mathbb R^d\cup\{\infty\}$ be the one-point compactification, and let $P_t$ be the heat semigroup on $\mathbb R^d$ with generator $\tfrac12\Delta$, extended to $C(S)$ by $P_t f(\infty)=f(\infty)$. Fix a quadratic branching coefficient $b>0$. Let $X$ be the Markov process with values in the finite nonnegative Borel measures on $S$ whose transition Laplace functionals, for every such initial measure $\nu$ and every nonnegative $f\in C(S)$, are

$$\mathbb E_\nu[e^{-\langle X_t,f\rangle}]=e^{-\langle\nu,u_t\rangle},\qquad u_t=P_t f-b\int_0^t P_{t-r}(u_r^2)\,dr,$$

where $u$ is the nonnegative mild solution, $\mathbb E_\nu$ denotes expectation for $X_0=\nu$, and $\langle\nu,f\rangle=\int_S f\,d\nu$.

Let $g\in C(S)$ satisfy $0<g<1$ on $S$, with smooth restriction to $\mathbb R^d$ and all partial derivatives extending continuously to $S$. For each finite initial measure $\nu$, there are $t_0>0$, $C<\infty$, and $\eta>0$ such that, for all $s\ge 0$ and $h>0$ with $s+h<t_0$,

$$\mathbb E_\nu\left[\left|\langle X_{s+h},g\rangle-\langle X_s,g\rangle\right|^4\right]\le C h^{1+\eta}.$$

## Sources

- S. Watanabe, *A limit theorem of branching processes and continuous state branching processes*, Journal of Mathematics of Kyoto University 8 (1968), 141–167, <https://doi.org/10.1215/kjm/1250524180>. Section 3, equation (3.3) for the integral iteration; proof of Theorem 3.1, p. 160, for the fourth-moment estimate preceding the application of Kolmogorov’s theorem; and the example on p. 161, equations (3.8)–(3.9), for the heat-semigroup specialization.
