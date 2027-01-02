# First exit of a continuous real path from an open interval

Let $a,b\in\mathbb R$ and let $x:[0,\infty)\to\mathbb R$ be continuous with $a<x(0)<b$. Define the exit time and the two first hitting times by

$$
T=\inf\{t\ge 0:x(t)\notin(a,b)\},\qquad
\tau_c=\inf\{t\ge 0:x(t)=c\}\quad(c\in\{a,b\}),
$$

where $\inf\varnothing=+\infty$. Suppose $T<+\infty$. Then $0<T=\min\{\tau_a,\tau_b\}$ and $x(T)\in\{a,b\}$. More precisely,

$$
\begin{aligned}
x(T)=b &\iff T=\tau_b<\tau_a,\\
x(T)=a &\iff T=\tau_a<\tau_b.
\end{aligned}
$$

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Adjoining both infinities to the real line](../../../SetTheory/number-systems/the-extended-real-line/adjoining-both-infinities-to-the-real-line.md)

## Proof depends on

- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)
- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [A nonempty closed set of times bounded below has a first time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/least-time-in-a-closed-set.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- The first-exit result is derived here.
