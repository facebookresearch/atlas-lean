# Path-variance cancellation for paired tree observations

Let $d\ge3$, $b=d-1$, and $0<\theta\le b^{-1/2}$. Let $\nu$ be the planted free Ising observation law, and let $\pi$ be an invariant probability law on pairs $(X,X')$ with both marginals $\nu$. Suppose $g_e$ is an equivariant square-integrable real observable indexed by directed edges. Put

$$
D_e=g_e(X)-g_e(X'),\qquad S=\mathbb E_\pi D_e^2.
$$

The value of $S$ is independent of the directed edge. There is $C_d<\infty$, depending only on $d$, such that for every simple path $v_0,\ldots,v_r$ with $r\ge1$,

$$
\mathbb E_\pi\left[\left(\sum_{i=1}^rD_{(v_{i-1},v_i)}\right)^2\right]\le C_drS,
$$

and the same bound holds when every directed edge in the sum is reversed.

## Depends on

- [Posterior fields and response coefficients for free Ising observations](posterior-fields-and-response-coefficients.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 6 and Proposition 6.1, pp. 28–34](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
