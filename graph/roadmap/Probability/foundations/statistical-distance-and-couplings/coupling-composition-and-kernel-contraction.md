# Sequential composition of couplings and contraction of a common kernel

Let $p, q$ be discrete distributions on $\alpha$, and write $p f$ for the mixture $\sum_a p(a)\, f(a)$ of a Markov kernel $f$ from $\alpha$ to $\beta$ (a discrete distribution $f(a)$ on $\beta$ for each $a$). Disagreement bounds $\varepsilon, \eta$ lie in $[0, \infty]$.

1. If $p, q$ are [coupled within](approximate-coupling.md) $\varepsilon$ and $f(a), g(a)$ are coupled within $\eta$ for every $a$ in the support of $q$, then $p f$ and $q g$ are coupled within $\varepsilon + \eta$.
2. If $p, q$ are coupled within $\varepsilon$, $r, s$ are discrete distributions on $\beta$ coupled within $\eta$, and $h : \alpha \times \beta \to \gamma$, then the law of $h(a, b)$ for independent $a \sim p$ and $b \sim r$ and the law of $h(a, b)$ for independent $a \sim q$ and $b \sim s$ are coupled within $\varepsilon + \eta$.
3. If $\alpha$ and $\beta$ are finite and $K$ is a Markov kernel from $\alpha$ to $\beta$, then $\delta(p K, q K) \le D\, \delta(p, q)$, where $\delta$ is the [total variation distance](../../convergence-of-measures/total-variation-distance/total-variation-dist.md) and $D = \max_{a, a'} \delta(K(a), K(a'))$ is the largest distance between rows of $K$.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, "Markov Chains and Mixing Times", American Mathematical Society, 2nd ed., 2017, §4.2, Proposition 4.7, and §4.4, proof of Lemma 4.11, equations (4.26)–(4.28). The source applies the row-distance argument to powers of one transition matrix; the statement for arbitrary kernels and the additive disagreement bounds are derived here.
