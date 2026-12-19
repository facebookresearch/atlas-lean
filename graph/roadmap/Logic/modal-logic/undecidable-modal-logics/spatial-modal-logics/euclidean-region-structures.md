# Full Euclidean concrete region structures

For a natural number $n \in \mathbb{N}$ (representing the positive Euclidean dimension $n + 1 \geq 1$) and a choice $\mathrm{x} \in \{\mathrm{reg}, \mathrm{conv}, \mathrm{rect}\}$ of one of the three standard Euclidean region families, the *Euclidean concrete region structure* $\mathfrak{R}(\mathbb{R}^{n+1}, \mathbb{R}^{n+1}_{\mathrm{x}})$ is the [concrete region structure](modal-logics-of-topological-relations.md) in universe $0$ whose ambient [topological space](../../../../Topology/topological-spaces/topological-space.md) is $\mathbb{R}^{n+1}$ (modeled as $\{0, \dots, n\} \to \mathbb{R}$ with the product topology) and whose region family is:

- for $\mathrm{x} = \mathrm{reg}$: the full family $\mathbb{R}^{n+1}_{\mathrm{reg}}$ of all regions (all nonempty regular closed subsets) of $\mathbb{R}^{n+1}$;
- for $\mathrm{x} = \mathrm{conv}$: the [convex regular closed regions](euclidean-convex-regions.md) $\mathbb{R}^{n+1}_{\mathrm{conv}}$;
- for $\mathrm{x} = \mathrm{rect}$: the [closed hyper-rectangles](euclidean-hyper-rectangles.md) $\mathbb{R}^{n+1}_{\mathrm{rect}}$.

Because the parameter $n \in \mathbb{N}$ shifts the dimension to $n + 1$, $n = 0$ gives the real line $\mathbb{R}^1$ and zero-dimensional space is excluded.

## Remarks

For modal validity on these structures, see [RCC8 modal validity over full Euclidean region families](rcc8-validity-over-euclidean-regions.md) and [Valid Euclidean iff valid In](../valid-euclidean-iff-valid-in.md).

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, [doi:10.2168/LMCS-2(2:5)2006](https://doi.org/10.2168/LMCS-2(2:5)2006), [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2): Section 2, pp. 4–6 (concrete region structures over $\mathbb{R}^n$ for $n \geq 1$) and Section 4, pp. 9–10.
