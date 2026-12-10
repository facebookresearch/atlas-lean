# Regular closed sets and frames

Let $T$ be a [topological space](../../../../../Topology/topological-spaces/topological-space.md). A set $X \subseteq T$ is *regular closed* when it is the [closure](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) of its [interior](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md), $X = (X^\circ)^-$. The regular closed subsets of $T$ form a Boolean algebra $\mathrm{RC}(T)$, ordered by inclusion, with the operations $X + Y = X \cup Y$, $X \cdot Y = ((X \cap Y)^\circ)^-$ and $-X = (T \setminus X)^-$, and with $0 = \emptyset$ and $1 = T$. A *frame* is a pair $(T, \mathcal{S})$ of a topological space $T$ and a Boolean subalgebra $\mathcal{S}$ of $\mathrm{RC}(T)$.

## Remarks

The source defines: "We call $X$ *regular closed* if it is the closure of an open set—equivalently, if $X = (X^\circ)^-$. We denote by $\mathsf{RC}(T)$ the set of regular closed subsets of $T$. It is a standard result that $\mathsf{RC}(T)$ forms a complete Boolean algebra, with operations $\sum A = (\bigcup A)^-$, $\prod A = ((\bigcap A)^\circ)^-$ and $-X = (T \setminus X)^-$ (see, e.g. [Koppelberg 1989]). The partial order induced by this Boolean algebra is simply $(T, \subseteq)$; we often write $X \leq Y$ in preference to $X \subseteq Y$ where $X$ and $Y$ are regular closed. Note that, if $A = \{X_1, X_2\}$, then $\sum A = X_1 + X_2 = X_1 \cup X_2$." (p. A:7), and "A *frame* is a pair $(T, \mathcal{S})$, where $T$ is a topological space, and $\mathcal{S}$ is a Boolean sub-algebra of $\mathsf{RC}(T)$." (p. A:8). In the interpretation of its languages it sets "$0^{\mathfrak{I}} = \emptyset$ and $1^{\mathfrak{I}} = T$" (p. A:8).

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Sources

- R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, "Topological logics with connectedness over Euclidean spaces", *ACM Transactions on Computational Logic* 14(2), article 13, pp. 13:1–13:48, 2013, [doi:10.1145/2480759.2480765](https://doi.org/10.1145/2480759.2480765); read in the [authors' copy](https://titan.dcs.bbk.ac.uk/~roman/papers/acm-8.4.pdf) of the final version, typeset on 1 June 2013 with pages numbered A:1 to A:46, whose page and section numbers are used here: Sections 2.1 and 2.2, pp. A:7–A:8 (regular closed sets and frames), and Section 2.3, p. A:8 (the constants $0$ and $1$).
