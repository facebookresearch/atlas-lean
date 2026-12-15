# Pullback of labelled graphs

Use the notions of [labelled graphs](labelled-graphs.md). For $\mathcal A$-labelled graphs $\alpha_i : \mathcal G_i \to \mathcal A$ ($i = 1, 2$), the *pullback* $\mathcal G_1 \times_{\mathcal A} \mathcal G_2$ is the graph whose vertices are the pairs $(u_1, u_2)$ of vertices with $\alpha_1(u_1) = \alpha_2(u_2)$ and whose edges are the pairs $(e_1, e_2)$ of edges with $\alpha_1(e_1) = \alpha_2(e_2)$, with $(e_1, e_2)^\pm = (e_1^\pm, e_2^\pm)$ and, in the unoriented case, $(e_1, e_2)' = (e_1', e_2')$. It is $\mathcal A$-labelled by $(u_1, u_2) \mapsto \alpha_1(u_1)$.

## Depends on

- [Labelled graphs](labelled-graphs.md)

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.3 (pullbacks).
