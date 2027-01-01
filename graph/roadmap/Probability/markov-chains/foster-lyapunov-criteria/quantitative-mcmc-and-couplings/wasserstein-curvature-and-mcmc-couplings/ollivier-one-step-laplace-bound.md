# One-step Laplace bound from local Lipschitz variance

Let $P$ be a Markov kernel on a Polish metric space $(E,d)$ with finite first-moment transition laws and finite, positive granularity $\sigma_\infty$. Write $P\varphi(x)=\int_E\varphi(y)\,P_x(dy)$, and let $A(x)$ be the local Lipschitz variance scale. If $\varphi:E\to\mathbb R$ is $\alpha$-Lipschitz with $0\le\alpha\le1$ and $0<\lambda\le1/(3\sigma_\infty)$, then for every $x\in E$,

$$
P(e^{\lambda\varphi})(x)\le\exp\!\bigl(\lambda P\varphi(x)+\lambda^2\alpha^2 A(x)\bigr).
$$

The displayed cutoff uses positive granularity. No curvature lower bound appears in this one-step estimate.

## Depends on

- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Granularity of a Markov kernel](ollivier-markov-kernel-granularity.md)
- [Expectation under the chain started from a point](../../../construction-of-markov-chains/markov-expectation.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009), 810–864 ([DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001)); [author copy](https://www.yann-ollivier.org/rech/publs/curvmarkov.pdf), Lemma 38 and its proof, pp. 30–31; the proof uses the second-order Taylor bound on the support of $P_x$.
