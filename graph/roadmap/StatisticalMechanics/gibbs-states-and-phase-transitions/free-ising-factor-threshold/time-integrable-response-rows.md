# Time-integrable response rows for free Ising posterior fields

Let $d\ge3$, put $b=d-1$, and assume $0<\theta\le b^{-1/2}$. For the posterior response coefficients $c_{vu}(t)$, put

$$
A_v(t)=\sum_u c_{vu}(t)^2,
\qquad \omega(t)=\min\{\sqrt t,1\}.
$$

If $b\theta^2<1$, then for every $t\ge0$,

$$
A_v(t)\le1+\frac{d\theta^2}{1-b\theta^2}.
$$

If $b\theta^2=1$, there is a constant $C<\infty$, depending only on $d$, such that for every $t>0$,

$$
\mathbb E A_v(t)\le\frac C{\omega(t)}.
$$

In either case, $\int_0^T\mathbb E A_v(t)\,dt<\infty$ for every finite $T$. The same fixed-time and integrated bounds hold with $\sum_u C_{vu}(t)^2$ in place of $A_v(t)$, where $C_{vu}$ is the conditional covariance.

## Depends on

- [Posterior fields and response coefficients for free Ising observations](posterior-fields-and-response-coefficients.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 3 and Proposition 3.5, pp. 8–13](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
