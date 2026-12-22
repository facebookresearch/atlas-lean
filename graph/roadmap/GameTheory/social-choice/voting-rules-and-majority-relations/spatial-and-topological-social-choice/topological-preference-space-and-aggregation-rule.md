# Topological preference space and aggregation rule

Let $m\ge 2$ and $n\ge 1$, and let $\langle\cdot,\cdot\rangle$ be the Euclidean inner product on $\mathbb{R}^m$. Each unit vector $p$ in the sphere $S^{m-1}=\{p\in\mathbb{R}^m : \langle p,p\rangle=1\}$ determines the *linear preference* $\succsim_p$ on $\mathbb{R}^m$ given by $y\succsim_p z$ iff $\langle p,y\rangle\ge\langle p,z\rangle$. Distinct unit vectors give distinct preferences, and the *space of linear preferences* on $\mathbb{R}^m$ is $S^{m-1}$ with its usual topology. An *aggregation rule* for $n$ voters is a map $F\colon(S^{m-1})^n\to S^{m-1}$. It is

- *continuous* if it is continuous for the product topology on $(S^{m-1})^n$;
- *anonymous* if $F(p_{\sigma(1)},\dots,p_{\sigma(n)})=F(p_1,\dots,p_n)$ for every permutation $\sigma$ of $\{1,\dots,n\}$ and all $p_1,\dots,p_n\in S^{m-1}$;
- *respectful of unanimity* if $F(p,\dots,p)=p$ for every $p\in S^{m-1}$.

## Depends on

None beyond Euclidean space, its inner product and the product topology.

## Sources

- Graciela Chichilnisky, *Social choice and the topology of spaces of preferences*, *Advances in Mathematics* 37(2):165–176, 1980, [doi:10.1016/0001-8708(80)90032-8](https://doi.org/10.1016/0001-8708(80)90032-8) (not read; unverified).
- Luc Lauwers, *Topological social choice*, *Mathematical Social Sciences* 40(1):1–39, 2000, [doi:10.1016/s0165-4896(99)00036-0](https://doi.org/10.1016/s0165-4896(99)00036-0), Section 1 and Section 4.1 (linear preferences as points of the unit sphere) and Section 2.3 (Chichilnisky rules: anonymity, unanimity and continuity for the product topology).
