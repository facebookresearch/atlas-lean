# Affine betweenness structures

**Definition.** For $n \ge 1$ let $d$ be the Euclidean metric on $\mathbb R^n$ and let $\beta(s, t, u)$ hold iff $d(s, u) = d(s, t) + d(t, u)$. For $T \subseteq \mathbb R^n$, $(T, \beta)$ denotes $T$ with the restriction of $\beta$ to $T$. The *unary expansion class* $\mathcal E(T, \beta)$ is the class of all structures $(T, \beta, P)$ with $P \subseteq T$ arbitrary, the empty subset included, and the *unary expansion class with a finite predicate* $\mathcal F(T, \beta)$ requires $P$ to be finite; the *first-order theory* of such a class is the set of first-order sentences in the vocabulary $\{\beta, P\}$ true in all its members.

*Lines and flats.* A *line in $T$* is a set $L \subseteq T$ with two distinct points, all of whose points are collinear, and such that for distinct $s, t \in L$ every $u \in T$ with $\beta(s, u, t)$ or $\beta(s, t, u)$ lies in $L$. A nonempty $U \subseteq \mathbb R^n$ is a *linearly regular $m$-dimensional flat* if its affine span has dimension $m$, where $m$ is a nonnegative integer, is *linearly complete* (every line of $U$ is dense in the corresponding real line) and *linearly closed* (two distinct lines of $U$ whose real extensions meet have a common point in $U$). $T$ *extends linearly in $m$D* if there are a linearly regular $m$-dimensional flat $S$, a point $x \in S \cap T$ and $\varepsilon > 0$ with $\{u \in S \mid d(x, u) < \varepsilon\} \subseteq T$.

## Related topics

- [Affine Betweenness Data](affine-betweenness-data.md): the predicates and defining properties of affine betweenness geometry in real Euclidean dimension $n + 1$: for a subset, its lines, its linearly regular flats and local linear extension, with their defining equivalences, and restricted betweenness as the equality of distances.
- [Unary Expansion Theory](unary-expansion-theory.md): the first-order theory of all unary expansions of $T$.
- [Finite Unary Expansion Theory](finite-unary-expansion-theory.md): the first-order theory of the unary expansions of $T$ with a finite predicate.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, pp. 1–23, <https://doi.org/10.2168/LMCS-9(4:26)2013>; numbers from arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Section 2.3 (betweenness, lines, flats, extending linearly, unary expansion classes) and Section 1.
