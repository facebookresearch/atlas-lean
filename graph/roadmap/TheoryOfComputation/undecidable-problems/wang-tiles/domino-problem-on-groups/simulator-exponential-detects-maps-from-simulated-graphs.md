# The simulator exponential detects maps from simulated graphs

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md) and of the [path subdivision and deflation](path-subdivision-and-deflation.md). Let $\mathcal A$ and $\mathcal B$ be graphs and let $\mathcal S$ be an $(\mathcal A, \mathcal B)$-simulator with labellings $\alpha : \mathcal S \to \mathcal A$ and $\beta : \mathcal S \to \mathcal B^*$.

**Sink extension.** For a $\mathcal B$-labelled graph $\mathcal H$, the $\mathcal B^*$-labelled graph $\mathcal H^\sharp$ is obtained from the path subdivision $\mathcal H^*$ by adding, for every edge $c$ of $\mathcal B$, two vertices $(-, c)$ and $(+, c)$ with label $c$, and, for every edge $e$ of $\mathcal H$ with label $c$, an edge labelled $(0, c, 1)$ from $e^-$ to $(-, c)$, an edge labelled $(1, c, 0)$ from $(+, c)$ to $e^+$, edges labelled $(1, c, 1)$ from $(+, c)$ to each of $(+, c)$, $(-, c)$ and the vertex $e$, and edges labelled $(1, c, 1)$ from each of the vertex $e$ and $(-, c)$ to $(-, c)$.

**Exponential.** For a $\mathcal B^*$-labelled graph $\mathcal K$, the $\mathcal A$-labelled graph $\mathcal K^{\mathcal S}$ has a vertex $(f, v)$ for each vertex $v$ of $\mathcal A$ and each morphism $f$ of $\mathcal B^*$-labelled graphs from $\alpha^{-1}(v)$ to $\mathcal K$, and an edge $(f, c)$ for each edge $c$ of $\mathcal A$ and each morphism $f$ of $\mathcal B^*$-labelled graphs from $\alpha^{-1}(\overline c)$ to $\mathcal K$. Here $\overline c = \{c, c^-, c^+\}$ (and $\overline c = \{c, c', c^-, c^+\}$ in the unoriented case), and $\alpha^{-1}(\cdot)$ is the subgraph of $\mathcal S$ above the given part of $\mathcal A$, labelled by $\beta$. The endpoints are $(f, c)^\pm = (f|_{\alpha^{-1}(c^\pm)}, c^\pm)$, in the unoriented case $(f, c)' = (f', c')$ with $f'(e) = f(e')$ and $f'(e^\pm) = f(e^\mp)$, and the label of $(f, x)$ is $x$. For a $\mathcal B$-labelled graph $\mathcal H$, write $\mathcal H^{\mathcal S} = (\mathcal H^\sharp)^{\mathcal S}$.

**Lemma (Bartholdi and Salo).** Let $\mathcal G$ be an $\mathcal A$-labelled graph and $\mathcal H$ a $\mathcal B$-labelled graph.

1. If $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal H^{\mathcal S})$ is nonempty, then $\mathrm{Hom}_{\mathcal B}(\mathcal G \rtimes \mathcal S, \mathcal H)$ is nonempty.
2. If $\mathcal G \rtimes \mathcal S$ is weakly étale, then $\mathrm{Hom}_{\mathcal B}(\mathcal G \rtimes \mathcal S, \mathcal H)$ is nonempty if and only if $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal H^{\mathcal S})$ is nonempty.
3. If $\mathcal A$, $\mathcal S$ and $\mathcal H$ are finite, then $\mathcal H^{\mathcal S}$ is finite and can be computed from $\mathcal S$ and $\mathcal H$.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Path subdivision and deflation](path-subdivision-and-deflation.md)

## Proof sketch

Items 1 and 2 combine two facts. Currying gives, for every $\mathcal B^*$-labelled graph $\mathcal K$, a bijection between the morphisms $\mathcal G \times_{\mathcal A} \mathcal S \to \mathcal K$ of $\mathcal B^*$-labelled graphs and the morphisms $\mathcal G \to \mathcal K^{\mathcal S}$ of $\mathcal A$-labelled graphs (Lemma 2.8 of the source). For a $\mathcal B^*$-labelled graph $\mathcal P$, a morphism $\mathcal P \to \mathcal H^\sharp$ restricts along coherent paths to a morphism $\mathcal P^\flat \to \mathcal H$; conversely, when $\mathcal P^\flat$ is weakly étale, a morphism $\mathcal P^\flat \to \mathcal H$ extends to $\mathcal P \to \mathcal H^\sharp$, sending vertices off coherent paths to the added vertices $(\pm, c)$ (Lemma 2.11). Take $\mathcal K = \mathcal H^\sharp$ and $\mathcal P = \mathcal G \times_{\mathcal A} \mathcal S$, whose deflation is $\mathcal G \rtimes \mathcal S$. For item 3, $\mathcal K^{\mathcal S}$ has one vertex or edge for each vertex or edge $x$ of $\mathcal A$ and each label-preserving map from the finite graph $\alpha^{-1}(\overline x)$ into the finitely many vertices and edges of $\mathcal H^\sharp$ with the labels $\beta$ takes there, and these maps can be listed.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.3 (the exponential and Lemma 2.8), Section 2.4 (the graph $\mathcal G^\sharp$ and Lemma 2.11), Section 2.5 (the exponential $\mathcal H^{\mathcal S} = (\mathcal H^\sharp)^{\mathcal S}$ and Lemma 2.16), and the proof of Theorem 3.4, which computes the finite graph $\mathcal F^{\mathcal S}$.
