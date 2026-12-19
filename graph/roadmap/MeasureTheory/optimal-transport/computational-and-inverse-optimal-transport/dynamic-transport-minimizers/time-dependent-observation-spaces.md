# Time-dependent observation spaces

For real Hilbert spaces $H_t$ indexed by $t\in[0,1]$, take a real Banach space $V$ and, almost everywhere, bounded linear maps $i_t:V\to H_t$ with uniformly bounded norms and dense ranges. For each $a,b\in V$ require $t\mapsto\langle i_t a,i_t b\rangle$ to be Lebesgue measurable.

A section $f(t)\in H_t$ is strongly measurable if it is almost everywhere a norm limit of $i_t s_n(t)$ for $V$-valued simple functions $s_n$. Each $s_n$ is a finite sum of fixed vectors times indicators of pairwise disjoint Lebesgue-measurable subsets of $[0,1]$. Write $Y$ for the space of such sections modulo almost-everywhere equality with $\|f\|_Y^2=\int_0^1\|f(t)\|_{H_t}^2\,dt<\infty$.

On the spatial closure $\overline\Omega$, the bounded linear observations $K_t^*:\mathcal M(\overline\Omega)\to H_t$ are almost everywhere adjoints of bounded maps $K_t:H_t\to C(\overline\Omega)$, equivalently weak-star to weak continuous. Require an essentially uniform operator norm bound and strong measurability of $t\mapsto K_t^*\sigma$ for every fixed measure $\sigma$.

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md): the spatial domain and measure convention.
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

None.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), §3.1 (H1)–(H3), p. 2359; Definitions 3.1–3.2 and 3.11, pp. 2360–2362 (sections); §4 (K1)–(K3), p. 2362 (observations).
