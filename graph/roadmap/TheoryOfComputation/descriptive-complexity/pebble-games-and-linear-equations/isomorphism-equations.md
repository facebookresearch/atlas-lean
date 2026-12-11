# Continuity and adjacency equations for graph isomorphism

Let $G,H$ be finite simple graphs on nonempty vertex sets $U,V$, with adjacency matrices $A,B$. For a set $p\subseteq U\times V$ write $p+ab=p\cup\{(a,b)\}$, so adding a pair already present does not change $p$. Variables $X_p$ are indexed by sets of pairs, not just by partial bijections.

The normalization is $X_{\varnothing}=1$. For each level $\ell\ge1$, every $|p|=\ell-1$, $a\in U$ and $b\in V$, the **continuity** equations $\mathrm{Cont}(\ell)$ are

$$
X_p=\sum_{v\in V}X_{p+av}=\sum_{u\in U}X_{p+ub}.
$$

With the same indices, **compatibility** $\mathrm{Comp}_{A,B}(\ell)$ is

$$
\sum_{u\in U} A_{au}X_{p+ub}=\sum_{v\in V}X_{p+av}B_{vb}.
$$

Continuity relates a weight to its extensions; compatibility relates extensions along edges of the two graphs.

## Depends on

- [Finite simple graphs](../../complexity-classes/weisfeiler-leman-complexity/graph.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5, “The equations”, pp. 20–21.
