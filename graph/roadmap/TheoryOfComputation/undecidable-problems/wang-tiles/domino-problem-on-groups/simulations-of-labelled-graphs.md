# Simulations of labelled graphs

Use the notions of [labelled graphs](labelled-graphs.md), of the [pullback](pullback-of-labelled-graphs.md), and of the [path subdivision and deflation](path-subdivision-and-deflation.md). For graphs $\mathcal A$ and $\mathcal B$, an *$(\mathcal A, \mathcal B)$-simulator* is a graph $\mathcal S$ with two labellings $\alpha : \mathcal S \to \mathcal A$ and $\beta : \mathcal S \to \mathcal B^*$. The *image* of an $\mathcal A$-labelled graph $\mathcal G$ under $\mathcal S$ is the $\mathcal B$-labelled graph

$$\mathcal G \rtimes \mathcal S = (\mathcal G \times_{\mathcal A} \mathcal S)^\flat,$$

where the pullback $\mathcal G \times_{\mathcal A} \mathcal S$ (taken with $\alpha$) is $\mathcal B^*$-labelled through $\beta$ on its second coordinate. An $\mathcal A$-labelled graph $\mathcal G$ *simulates* a $\mathcal B$-labelled graph $\mathcal H$ if $\mathcal H$ is isomorphic, as a $\mathcal B$-labelled graph, to $\mathcal G \rtimes \mathcal S$ for some finite $(\mathcal A, \mathcal B)$-simulator $\mathcal S$.

## Depends on

- [Labelled graphs](labelled-graphs.md)
- [Pullback of labelled graphs](pullback-of-labelled-graphs.md)
- [Path subdivision and deflation](path-subdivision-and-deflation.md)

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.5, Definition 2.12 (simulators) and the definitions of the image $\mathcal G \rtimes \mathcal S$ and of simulation that follow it.
