# A universal factor of IID for the free uniform spanning forest

Code simple graphs on $\mathbb N$ by symmetric Boolean adjacency matrices with false diagonal, and possible undirected edges by strictly increasing endpoint pairs. Give the graph codes and real vertex labels their product Borel structures (restricted to the graph codes for the first factor), and give the edge codes the discrete structure.

There is a single jointly Borel rule $\Phi(G,U,e)\in\{0,1\}$ on graph codes, real vertex labels, and possible edges. It has no distinguished vertex. For every permutation $\tau$ of $\mathbb N$, every graph code, every labelling (including tied labels), and every possible edge,

$$
\Phi(\tau G,U\circ\tau^{-1},\tau e)=\Phi(G,U,e),
$$

where the endpoints of $\tau e$ are sorted. For every connected locally finite graph $G$ on $\mathbb N$ and any probability-space realization of measurable labels with independent uniform $[0,1]$ finite marginals, each output edge bit is measurable. For every increasing exhaustion by finite nonempty connected subgraphs containing every edge in the union, and all finite sets $A,B$ of possible edges, the probability of the output including $A$ and avoiding $B$ is the limit of the proportions of spanning trees on those subgraphs that include $A$ and avoid $B$. Edges outside a finite subgraph are absent in its tree configuration; the subgraphs need not be induced, and their boundary vertices are not identified.

## Depends on

- [Free uniform spanning forest factor rule](../free-spanning-forests/free-spanning-forest-cylinder-law.md)
- [Graph code](../free-spanning-forests/graph-code.md)
- [Edge code](../free-spanning-forests/edge-code.md)
- [IID uniform vertex labels](../free-spanning-forests/is-vertex-label-iid.md)
- [Connected exhaustion](../free-spanning-forests/is-connected-exhaustion.md)
- [Finite cylinder probability](../free-spanning-forests/cylinder-probability.md)
- [Borel rule](../free-spanning-forests/rule-borel.md)
- [Equivariant rule](../free-spanning-forests/rule-equivariant.md)

## Proof depends on

- [Existence and uniqueness of the free uniform spanning forest law](free-uniform-spanning-forest-law.md)

## Expansion

Isolate graph-uniform noise on the space of possible edges, the Borel and relabelling properties of the posterior drift and assembled rule, and the law of its output. Specify the connection between the free law on actual edges and the cylinder law on possible edges, and keep pointwise covariance on tied label inputs.

## Remarks

See also [Invariant determinantal IID factors](../../point-processes/determinantal-and-rayleigh-laws/invariant-determinantal-iid-factor.md).

The source's claims beyond the statement above. “If $\Gamma$ is amenable and $E=\Gamma$, then $\mathbf P^Q$ is isomorphic to a Bernoulli process” (Lyons, ICM 2014, §5.2, Theorem 5.5, for a $\Gamma$-equivariant positive contraction $Q$ on $\ell^2(E)$ and a sofic group $\Gamma$).

On 9 December 2026 the graph-coded result was listed as a claim of the September 2026 preprint. The archived target and scope are [Claimed statement: `OAI.Problem336.fusf_is_factor_iid`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeUniformSpanningForest.lean#L141-L143), [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeUniformSpanningForest.json), and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md).

## Sources

- OpenAI, [`OAI.Problem336.fusf_is_factor_iid`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/SpanningForest/Factor.lean#L13-L15), with its [Comparator statement, lines 12–142](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/FreeUniformSpanningForest.lean#L12-L142), at revision `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`.
- [Comparator receipt: `FreeUniformSpanningForest`, run 38051470892, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/certs/openai-math-kernel.json#L6554-L6580).
- OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf), unrefereed preprint, 25 September 2026, §1.1, Theorem 1.1, p. 2, for the accompanying graphwise formulation.
- R. Lyons, [*Determinantal probability: basic properties and conjectures*](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf), Proc. ICM (Seoul, 2014), §5.2, Theorem 5.5 ([arXiv:1406.2707](https://arxiv.org/abs/1406.2707)).
