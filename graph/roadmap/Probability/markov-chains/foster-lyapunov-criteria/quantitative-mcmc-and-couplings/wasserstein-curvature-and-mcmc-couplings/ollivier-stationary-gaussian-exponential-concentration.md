# Gaussian-to-exponential concentration of the invariant law

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws, uniformly positive Ollivier–Ricci curvature $\kappa(x,y)\ge\kappa>0$ for distinct $x,y$, and finite granularity $\sigma_\infty$. Let $\pi$ be its unique invariant probability measure with finite first moment. Set $D_x^2=A(x)/\kappa$ for the local Lipschitz variance scale $A(x)$, and $D^2=\int_E D_x^2\,\pi(dx)$. Suppose $x\mapsto D_x^2$ is $C$-Lipschitz for $C\ge0$.

In the nondegenerate range of the displayed parameters, put $b=\max(\sigma_\infty,2C/3)>0$ and $t_{\max}=D^2/b$ with $D^2>0$. For any $1$-Lipschitz $f:E\to\mathbb R$ and $t>0$, with $\pi(f)=\int_E f\,d\pi$,

$$
\pi\{x:f(x)\ge\pi(f)+t\}\le
\begin{cases}
\exp\!\bigl(-t^2/(6D^2)\bigr), & 0<t\le t_{\max},\\
\exp\!\bigl(-t_{\max}^2/(6D^2)-(t-t_{\max})/(3b)\bigr), & t>t_{\max}.
\end{cases}
$$

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Granularity of a Markov kernel](ollivier-markov-kernel-granularity.md)
- [Positive Ollivier–Ricci curvature implies spectral gap and ergodicity](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Iterating the Laplace bound under positive curvature](ollivier-iterated-laplace-bound.md)
- [Markov's inequality](../../../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, J. Funct. Anal. 256 (2009), 810–864 ([DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001)); [author copy](https://www.yann-ollivier.org/rech/publs/curvmarkov.pdf), Theorem 33, p. 29, for the two bounds and the cutoff; proof, pp. 30–31, for the Laplace iteration and exponential Chebyshev step.
