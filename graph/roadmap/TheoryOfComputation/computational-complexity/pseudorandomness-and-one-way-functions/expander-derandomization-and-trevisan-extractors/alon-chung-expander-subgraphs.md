# Alon–Chung lemma on induced subgraphs of spectral expanders

In any $D$-regular $(N, D, \lambda)$-expander, every vertex subset $S$ of density $\alpha = |S|/N$ spans at most $\frac{1}{2} D N (\alpha^2 + \lambda \alpha (1 - \alpha))$ edges and has average induced degree within $\lambda D (1 - \alpha)$ of $\alpha D$.

## Statement

Let $G = (V, E)$ be a $D$-regular graph on $N \ge 1$ vertices with normalized second-largest eigenvalue magnitude at most $\lambda \in [0, 1]$ (an $(N, D, \lambda)$-expander). For every subset $S \subseteq V$ of size $|S| = \alpha N$ ($\alpha \in [0, 1]$), let $e(S, S) = \mathbf{1}_S^\top A \mathbf{1}_S = \#\{(u, i) \in S \times [D] : \mathrm{Rot}_G(u, i)_1 \in S\}$, where the adjacency matrix $A$ counts parallel edges and loops with multiplicity. Then

$$
\bigl|e(S, S) - \alpha^2 D N\bigr| \le \lambda D N \alpha (1 - \alpha).
$$

In particular, whenever $S$ is nonempty, the average degree inside $G[S]$ satisfies $|e(S, S)/|S| - \alpha D| \le \lambda D (1 - \alpha)$. If $S$ is an independent set ($e(S, S) = 0$), then $\alpha^2 \le \lambda \alpha (1 - \alpha)$, which yields directly $\alpha(G) \le \lambda N / (1 + \lambda)$ (matching Hoffman's ratio bound when the minimum eigenvalue equals $-\lambda D$).

## Proof

Let $\mathbf{1}_S \in \mathbb{R}^V$ be the indicator vector of $S$ and write $\mathbf{1}_S = \alpha \mathbf{1} + v$ with $v \perp \mathbf{1}$. Then

$$
\|v\|_2^2 = \|\mathbf{1}_S\|_2^2 - \alpha^2 \|\mathbf{1}\|_2^2 = \alpha N (1 - \alpha),
$$

and since $A \mathbf{1} = D \mathbf{1}$ and $|\langle v, A v \rangle| \le \lambda D \|v\|_2^2$, expanding

$$
e(S, S) = \langle \mathbf{1}_S, A \mathbf{1}_S \rangle = \alpha^2 D N + \langle v, A v \rangle
$$

yields $|e(S, S) - \alpha^2 D N| \le \lambda D N \alpha (1 - \alpha)$.

## Depends on

- [$(N, D, \lambda)$-graph given by a rotation map](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)

## Proof depends on

- [$(N, D, \lambda)$-graph given by a rotation map](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)

## Background

- [Expander mixing lemma](../../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/expander-mixing-lemma.md): Two-set generalization bounding $e(S, T)$ for arbitrary subsets $S, T \subseteq V$.

## Sources

- N. Alon and F. R. K. Chung, "Explicit construction of linear sized tolerant networks", *Discrete Mathematics* 72(1–3):15–19, 1988, Lemma 2.3, [https://doi.org/10.1016/0012-365X(88)90189-6](https://doi.org/10.1016/0012-365X(88)90189-6).
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications", *Bulletin of the American Mathematical Society* 43(4):439–561, 2006, Section 2.4, [https://doi.org/10.1090/S0273-0979-06-01126-8](https://doi.org/10.1090/S0273-0979-06-01126-8).
