# Local Skorokhod J1 topology on the half-line

Let $(E,r)$ be a metric space. Write $D_E[0,\infty)$ for the right-continuous functions $x:[0,\infty)\to E$ with left limits at every positive time. For $T>0$, let $d_{J_1,T}$ be the [compact-interval Skorokhod metric](../skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md), defined using increasing homeomorphisms of $[0,T]$ and the supremum of the time and path errors.

The local $J_1$ topology is metrizable. In this topology a sequence $x_n$ converges to $x$ if and only if

$$d_{J_1,T}\bigl(x_n|_{[0,T]},x|_{[0,T]}\bigr)\longrightarrow0$$

for every $T>0$ at which $x(T-)=x(T)$. No convergence of these restrictions is required at horizons where $x$ jumps. This characterization does not specify a unique metric on the half-line.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

None.

## Expansion

State the construction of a compatible metric and the convergence lemma for restrictions at continuity horizons.

## Sources

- N. Freeman and J. M. Swart, [*Skorokhod’s topologies on path space*](https://alea.impa.br/articles/v23/23-34.pdf), ALEA 23 (2026), 919–961, §1.7, (1.40), Lemma 1.17 and (1.41); proof via §4.4, Lemma 4.8.
