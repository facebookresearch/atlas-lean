# First-order transductions of graph classes

Fix an integer $c\ge 1$. A *$c$-coloured graph* is a finite simple undirected graph with a map from its vertices to $\{1,\ldots,c\}$. In the language of this graph, $E(x,y)$ means that $x$ and $y$ are adjacent, and $C_i(x)$ means that $x$ has colour $i$. Each vertex has exactly one colour; not every colour has to occur.

Let $\varphi(x,y)$ be a first-order formula in this language. Its *one-dimensional, domain-preserving interpretation* of a coloured graph $G$ is the uncoloured graph $\varphi(G)$ on $V(G)$ with adjacency

$$
E_{\varphi(G)}(u,v)\quad\Longleftrightarrow\quad u\ne v\ \land\ G\models\bigl(\varphi(u,v)\lor\varphi(v,u)\bigr).
$$

Thus the formula need not be symmetric, and it cannot introduce a loop. For a class $\mathcal A$ of $c$-coloured graphs, write $\varphi(\mathcal A)=\{\varphi(G):G\in\mathcal A\}$.

A graph class $\mathcal C$ *transduces* a graph class $\mathcal D$ if there are a single $c\ge 1$ and a single formula $\varphi(x,y)$ such that, for every $H\in\mathcal D$, one can choose $G\in\mathcal C$, a $c$-colouring $\widehat{G}$ of $G$, and $W\subseteq V(G)$ with

$$
H\cong\varphi(\widehat{G})[W].
$$

Here $[W]$ means the subgraph induced by $W$. The formula is evaluated on the **whole** coloured input, even when its quantified witnesses are not kept in $W$. Every target must occur; there is no requirement that every choice of input, colouring and subset yield a member of $\mathcal D$.

## Examples

The formula $\neg E(x,y)$ gives the complement. The formula $\exists z\,(E(x,z)\land E(z,y))$ joins distinct vertices with a common neighbour. This is the “square” in the cited FOCS and STOC examples: an original edge is not retained merely because its endpoints were adjacent.

## Depends on

- [First-order formulas over graphs](../../../TheoryOfComputation/descriptive-complexity/fagin-s-theorem/fagin-fo.md)
- [Evaluation of a first-order formula in a graph](../../../TheoryOfComputation/descriptive-complexity/fagin-s-theorem/fagin-eval.md)

## Proof depends on

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §8.1, “Colored graphs,” “Interpretations” and “Transductions.”
- J. Dreier, N. Mählmann and S. Toruńczyk, [“Flip-breakability: a combinatorial dichotomy for monadically dependent graph classes”](https://doi.org/10.1145/3618260.3649739), STOC 2024, §1, p. 1551 (the four steps, complement and square); [full version, arXiv:2403.15201v2](https://arxiv.org/abs/2403.15201v2).
- J. Dreier and S. Toruńczyk, [“Merge-width and first-order model checking”](https://doi.org/10.1145/3717823.3718259), STOC 2025. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), §1, “Closure under interpretations and transductions,” describes the choice of $W$ with the formula evaluated in the expanded input.
