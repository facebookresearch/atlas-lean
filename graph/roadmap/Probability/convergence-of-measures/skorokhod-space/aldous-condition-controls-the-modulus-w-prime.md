# Aldous's condition controls the modulus w′

Let $(E,r)$ be a separable metric space and $T>0$. For each $n$ let $X^n$ be a process with paths in the [Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D([0,T],E)$, on its own probability space and adapted to a filtration $(\mathcal F^n_t)_{0\le t\le T}$, which need not be right-continuous. Suppose that for all $(\mathcal F^n_t)$-stopping times $\tau_n$ with values in $[0,T]$ and all constants $\delta_n\ge0$ with $\delta_n\to0$,

$$
r\bigl(X^n_{(\tau_n+\delta_n)\wedge T},X^n_{\tau_n}\bigr)\to0\quad\text{in probability}.
$$

For $x\in D([0,T],E)$ and $\delta>0$ let $w'(x,\delta)$ be the infimum, over the partitions $0=t_0<t_1<\dots<t_m=T$ with $t_i-t_{i-1}>\delta$ for every $i$, of $\max_i\sup_{s,t\in[t_{i-1},t_i)}r(x(s),x(t))$. Then, for every $\eta>0$,

$$
\lim_{\delta\to0}\ \limsup_{n\to\infty}\ \mathbb P\bigl(w'(X^n,\delta)\ge\eta\bigr)=0 .
$$

No compact containment is assumed. The truncation at $T$ matters: it makes the hypothesis exclude jumps at times that approach $T$.

## Expansion

A good expansion starts by finding, in the source below, the theorem that states the condition on stopping times, with its number and page. It then states on
separate pages:

- the uniform form of the condition, for all stopping times at once, and its extension to optional times $\sigma$ through the stopping times
  $(\sigma+1/m)\wedge T$, which handles a filtration that is not right-continuous;
- the bound for two optional times $\sigma\le\tau$ that are close and at which the path differs by more than $2\varepsilon$;
- the successive times at which the path moves away from its last value by more than $3\varepsilon$, which are optional times;
- the bound on their number and the partition with gaps above $\delta$ that they give, including the last interval before $T$.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

None.

## Sources

- D. Aldous, *Stopping times and tightness*, Annals of Probability 6 (1978), 335–340, for the condition on stopping times (not read; unverified). The statement for the modulus $w'$ of paths in a metric space on $[0,T]$ is derived here.
