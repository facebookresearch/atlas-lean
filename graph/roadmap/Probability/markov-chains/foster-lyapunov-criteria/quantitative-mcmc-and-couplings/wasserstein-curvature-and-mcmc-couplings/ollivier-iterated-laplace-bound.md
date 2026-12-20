# Iterating the Laplace bound under positive curvature

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws, coarse Ricci curvature at least $0<\kappa\le1$, and finite, positive granularity $\sigma_\infty$. Use the averaging operator $Ph(x)=\int_E h(y)\,P_x(dy)$ and its iterates, with $P^0h=h$. Write $A(x)$ for the local Lipschitz variance scale and suppose $x\mapsto A(x)/\kappa$ is $C$-Lipschitz, where $C\ge0$.

Let $f$ be $1$-Lipschitz and $\lambda>0$ satisfy $3\lambda\sigma_\infty\le1$ and $2\lambda C\le1$. Define $f_0=f$ and, for each integer $k\ge0$,

$$
f_{k+1}(x)=Pf_k(x)+\lambda A(x)(1-\kappa/2)^{2k}.
$$

Then for every integer $k\ge0$, $f_k$ is $(1-\kappa/2)^k$-Lipschitz, and $P^k(e^{\lambda f})(x)\le e^{\lambda f_k(x)}$ for every $x\in E$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Granularity of a Markov kernel](ollivier-markov-kernel-granularity.md)
- [Expectation under the chain started from a point](../../../construction-of-markov-chains/markov-expectation.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [One-step Laplace bound from local Lipschitz variance](ollivier-one-step-laplace-bound.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009), 810–864 ([DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001)); [author copy](https://www.yann-ollivier.org/rech/publs/curvmarkov.pdf), proof of Theorem 33 immediately after Lemma 38, p. 31, for the recursion, its Lipschitz seminorm, and the iterate bound.
