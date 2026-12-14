# Posterior fields and response coefficients for free Ising observations

Let $d\ge3$, let $0<\theta=\tanh\beta<1$, and sample a free Ising spin field $\sigma$ on the infinite $d$-regular tree together with independent standard Brownian motions $(B_v)$. Observe

$$
X_v(t)=t\sigma_v+B_v(t),
$$

and let $\mathcal F_t$ be the observation history through time $t$. For an oriented edge $v\to w$, let $T_{v\to w}$ be the component containing $v$ after deleting $\{v,w\}$, and define

$$
m_v=\mathbb E[\sigma_v\mid\mathcal F_t],\qquad
m_{v\to w}=\mathbb E[\sigma_v\mid\mathcal F_t^{T_{v\to w}}],
$$

with fields $h_v=\operatorname{atanh}m_v$ and $h_{v\to w}=\operatorname{atanh}m_{v\to w}$. Put

$$
\psi(z)=\operatorname{atanh}(\theta\tanh z),
\qquad
a(z)=\frac{1-\tanh^2 z}{1-\theta^2\tanh^2 z}.
$$

At each fixed time, almost surely,

$$
h_{v\to w}=X_v+\sum_{u\sim v,\,u\ne w}\psi(h_{u\to v}),
\qquad
h_v=X_v+\sum_{u\sim v}\psi(h_{u\to v}).
$$

These fields have causal progressively measurable Borel versions, the component version using only $T_{v\to w}$, with $|h_v-X_v|\le d\beta$ and $|h_{v\to w}-X_v|\le(d-1)\beta$. Along the simple path $v=v_0,\ldots,v_r=u$, define

$$
c_{vu}=\theta^r\prod_{i=1}^r a(h_{v_i\to v_{i-1}}),\qquad c_{vv}=1.
$$

Then

$$
\operatorname{Cov}(\sigma_v,\sigma_u\mid\mathcal F_t)=(1-m_v^2)c_{vu}.
$$

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 2 and Lemma 2.1, pp. 4–7](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
