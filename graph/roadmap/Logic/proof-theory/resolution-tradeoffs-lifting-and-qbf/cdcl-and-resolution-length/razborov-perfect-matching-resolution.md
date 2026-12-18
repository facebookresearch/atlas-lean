# Razborov: resolution lower bounds for perfect matching principles

For every graph without a perfect matching, the perfect matching principle requires resolution refutations of size exponential in the minimum degree divided by the square of the logarithm of the number of vertices.

**Theorem (Razborov, 2004).** For a finite hypergraph $H$ on vertex set $V$ with edge set $E$, the perfect matching principle $\mathrm{PM}(H)$ is the CNF in the variables $x_e$, $e \in E$, consisting of the clause $\bigvee_{e \ni v} x_e$ for every vertex $v$ and the clause $\neg x_e \vee \neg x_{e'}$ for every vertex $v$ and every pair of distinct edges $e, e'$ containing $v$; it is satisfiable exactly when $H$ has a perfect matching. Let $n(H) = |V|$, let $\delta(H)$ be the minimum vertex degree, $r(H)$ the maximum edge size and $\lambda(H)$ the maximum number of edges containing two given distinct vertices. Assume the nondegenerate case: $n(H) \ge 2$, every edge is nonempty, $\delta(H) \ge 1$ and $\lambda(H) \ge 1$ (so $E \ne \varnothing$ and $r(H) \ge 2$). If $H$ has no perfect matching, every resolution refutation of $\mathrm{PM}(H)$ has at least

$$
\exp\Bigl(\Omega\Bigl(\frac{\delta(H)}{\lambda(H)\, r(H)\, \log n(H)\, \bigl(r(H) + \log n(H)\bigr)}\Bigr)\Bigr)
$$

clauses. (If $\delta(H) = 0$, some vertex lies in no edge, its clause is the empty clause, and $\mathrm{PM}(H)$ has a refutation with one clause, consistent with the value $\exp(0) = 1$ of the bound below.) For a finite simple graph $G$ on $n \ge 3$ vertices with no perfect matching: if $\delta(G) \ge 1$, then $r(G) = 2$ and $\lambda(G) = 1$, and the hypergraph bound gives that every resolution refutation of $\mathrm{PM}(G)$ has at least $\exp\bigl(c\, \delta(G)/\log^2 n\bigr)$ clauses for an absolute constant $c > 0$; if $\delta(G) = 0$ (in particular if $E = \varnothing$), the bound $\exp(c \cdot 0/\log^2 n) = 1$ holds trivially, a single empty clause being present. In particular this applies to every simple graph with an odd number $n \ge 3$ of vertices.

## Expansion

Razborov introduces the pseudo-width of a clause, a measure of how many vertices the clause constrains that is robust under restrictions by partial matchings. A short refutation is hit by a random restriction that matches a random set of vertices (a random partial matching); with positive probability every clause of large pseudo-width is satisfied, so one obtains a refutation of $\mathrm{PM}(H')$ for a smaller hypergraph $H'$ with large minimum degree in which every clause has small pseudo-width. An adversary argument then shows that any refutation of $\mathrm{PM}(H')$ must contain a clause of large pseudo-width. The adversary never needs to extend a partial matching to a perfect one (which is impossible, since $H'$ has none); it only uses the local extension lemma: if $M$ is a partial matching of a simple graph covering fewer than $\delta$ vertices, then for any uncovered vertex $v$, some neighbour of $v$ is uncovered (at most $|V(M)| < \delta$ of its at least $\delta$ neighbours are covered), so $M$ extends to a matching that also covers $v$; the hypergraph version loses the factors $\lambda r$. Balancing the restriction and adversary parameters gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Resolution refutations, restrictions and the size–width method.
- Pseudo-width of clauses for matching principles and its behaviour under random partial-matching restrictions.
- The local extension lemma for partial matchings in (hyper)graphs of large minimum degree.

## Depends on

None.

## Proof depends on

- [Ben-Sasson–Wigderson for general resolution](../../../propositional-logic/resolution-size-and-width/refutation-narrow.md)

## Sources

- A. A. Razborov, "Resolution lower bounds for perfect matching principles", Journal of Computer and System Sciences 69(1) (2004), 3–27, [doi:10.1016/j.jcss.2004.01.004](https://doi.org/10.1016/j.jcss.2004.01.004) (main theorem for hypergraphs, with the bound in terms of $\delta$, $\lambda$, $r$ and $n$, and its simplification to $\exp(\Omega(\delta(G)/\log^2 n(G)))$ for ordinary graphs, both stated in the abstract and the introduction).
