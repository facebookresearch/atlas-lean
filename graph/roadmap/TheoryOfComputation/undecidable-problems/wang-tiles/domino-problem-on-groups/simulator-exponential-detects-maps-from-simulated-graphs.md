# The simulator exponential detects maps from simulated graphs

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md), of the [pullback](pullback-of-labelled-graphs.md) and of the [path subdivision and deflation](path-subdivision-and-deflation.md). On this page all graphs are oriented: none carries a reversal. Let $\mathcal A$ and $\mathcal B$ be graphs and let $\mathcal S$ be an $(\mathcal A, \mathcal B)$-simulator with labellings $\alpha : \mathcal S \to \mathcal A$ and $\beta : \mathcal S \to \mathcal B^*$.

**Sink extension.** For a $\mathcal B$-labelled graph $\mathcal H$, the $\mathcal B^*$-labelled graph $\mathcal H^\sharp$ is obtained from the path subdivision $\mathcal H^*$ by adding, for every edge $c$ of $\mathcal B$:

- two vertices $(-, c)$ and $(+, c)$ with label $c$;
- edges labelled $(1, c, 1)$: a loop at $(-, c)$, a loop at $(+, c)$, and an edge from $(+, c)$ to $(-, c)$;
- an edge labelled $(0, c, 1)$ from each vertex of $\mathcal H$ with label $c^-$ to $(-, c)$, and an edge labelled $(1, c, 0)$ from $(+, c)$ to each vertex of $\mathcal H$ with label $c^+$;
- for each edge $e$ of $\mathcal H$ with label $c$, edges labelled $(1, c, 1)$ from $(+, c)$ to the vertex $e$ and from the vertex $e$ to $(-, c)$.

**Exponential.** For a vertex $v$ of $\mathcal A$ let $\overline v$ be the graph with one vertex, labelled $v$. For an edge $c$ of $\mathcal A$ let $\overline c$ be the graph with two distinct vertices $0$ and $1$ and one edge from $0$ to $1$, labelled $c^-$, $c^+$ and $c$; it has two distinct vertices even when $c$ is a loop. Write $\mathcal S_x = \mathcal S \times_{\mathcal A} \overline x$ for the pullback, $\mathcal B^*$-labelled through $\beta$ on its first coordinate. For a $\mathcal B^*$-labelled graph $\mathcal K$, the $\mathcal A$-labelled graph $\mathcal K^{\mathcal S}$ has a vertex $(f, v)$ for each vertex $v$ of $\mathcal A$ and each morphism of $\mathcal B^*$-labelled graphs $f : \mathcal S_v \to \mathcal K$, and an edge $(f, c)$ for each edge $c$ of $\mathcal A$ and each morphism of $\mathcal B^*$-labelled graphs $f : \mathcal S_c \to \mathcal K$. The tail of $(f, c)$ is $(f^-, c^-)$, where $f^-(s) = f(s, 0)$, and its head is $(f^+, c^+)$, where $f^+(s) = f(s, 1)$; the label of $(f, x)$ is $x$. For a $\mathcal B$-labelled graph $\mathcal H$, write $\mathcal H^{\mathcal S} = (\mathcal H^\sharp)^{\mathcal S}$.

**Lemma (Bartholdi and Salo).** Let $\mathcal G$ be an $\mathcal A$-labelled graph and $\mathcal H$ a $\mathcal B$-labelled graph.

1. If $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal H^{\mathcal S})$ is nonempty, then $\mathrm{Hom}_{\mathcal B}(\mathcal G \rtimes \mathcal S, \mathcal H)$ is nonempty.
2. If $\mathcal G \rtimes \mathcal S$ is weakly étale, then $\mathrm{Hom}_{\mathcal B}(\mathcal G \rtimes \mathcal S, \mathcal H)$ is nonempty if and only if $\mathrm{Hom}_{\mathcal A}(\mathcal G, \mathcal H^{\mathcal S})$ is nonempty.
3. If $\mathcal A$, $\mathcal S$ and $\mathcal H$ are finite, then $\mathcal H^{\mathcal S}$ is finite and can be computed from $\mathcal S$ and $\mathcal H$.

The source takes the part of $\mathcal S$ above $c$ and its endpoints as a subgraph of $\mathcal S$, which merges the parts above the tail and the head when $c$ is a loop, and adds the edges into $(-, c)$ and out of $(+, c)$ only at endpoints of edges of $\mathcal H$ with label $c$. Item 2 needs the two copies and the edges at every vertex with label $c^-$ or $c^+$, as above.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Pullback of labelled graphs](pullback-of-labelled-graphs.md)
- [Path subdivision and deflation](path-subdivision-and-deflation.md)

## Proof sketch

Items 1 and 2 combine two facts. Currying gives, for every $\mathcal B^*$-labelled graph $\mathcal K$, a bijection between the morphisms $\lambda : \mathcal G \times_{\mathcal A} \mathcal S \to \mathcal K$ and the morphisms $\mathcal G \to \mathcal K^{\mathcal S}$: a vertex $u$ goes to $(s \mapsto \lambda(u, s), \alpha(u))$, and an edge $e$ to $(f_e, \alpha(e))$ with $f_e(\sigma, \cdot) = \lambda(e, \sigma)$ on edges, $f_e(s, 0) = \lambda(e^-, s)$ and $f_e(s, 1) = \lambda(e^+, s)$ (Lemma 2.8 of the source). For a $\mathcal B^*$-labelled graph $\mathcal P$, a morphism $\mathcal P \to \mathcal H^\sharp$ restricts along coherent paths to a morphism $\mathcal P^\flat \to \mathcal H$, because the coherent paths of $\mathcal H^\sharp$ are those of $\mathcal H^*$: no coherent path enters $(+, c)$ or leaves $(-, c)$. Conversely, when $\mathcal P^\flat$ is weakly étale, a morphism $\mathcal P^\flat \to \mathcal H$, first changed to agree on coherent paths with the same endpoints and label (which keeps it a morphism), extends to $\mathcal P \to \mathcal H^\sharp$: a vertex on a coherent path goes to the vertex $e$ of $\mathcal H^*$ for the edge $e$ that the path maps to, which by weak étaleness does not depend on the path, since coherent paths through a common vertex have the same endpoints and label; a vertex off the coherent paths goes to $(+, c)$ if a walk of $k \ge 0$ edges labelled $(1, c, 1)$ followed by one edge labelled $(1, c, 0)$ leads from it to a vertex with label in $V(\mathcal B)$, and to $(-, c)$ otherwise (Lemma 2.11). Take $\mathcal K = \mathcal H^\sharp$ and $\mathcal P = \mathcal G \times_{\mathcal A} \mathcal S$, whose deflation is $\mathcal G \rtimes \mathcal S$. For item 3, $\mathcal K^{\mathcal S}$ has one vertex or edge for each vertex or edge $x$ of $\mathcal A$ and each label-preserving map from the finite graph $\mathcal S_x$ into the finitely many vertices and edges of $\mathcal H^\sharp$ with the labels $\beta$ takes there, and these maps can be listed.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Section 2.3 (the exponential and Lemma 2.8), Section 2.4 (the graph $\mathcal G^\sharp$ and Lemma 2.11), Section 2.5 (the exponential $\mathcal H^{\mathcal S} = (\mathcal H^\sharp)^{\mathcal S}$ and Lemma 2.16), and the proof of Theorem 3.4, which computes the finite graph $\mathcal F^{\mathcal S}$.
