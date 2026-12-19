# Least action principle for sandpiles on ℤ³

For a [sandpile configuration](periodic-plus-finite-abelian-sandpiles-on-z3.md) $S_0$ on $\mathbb{Z}^3$, write $\nabla^2 f(v) = \sum_{w \sim v} (f(w) - f(v))$ for a function $f \colon \mathbb{Z}^3 \to \mathbb{Z}$. If the set

$$\mathcal F = \{f \colon \mathbb{Z}^3 \to \mathbb{Z}_{\ge 0} \mid S_0(v) + \nabla^2 f(v) < 6 \text{ for all } v\}$$

is nonempty, then the odometer $N$ is finite, belongs to $\mathcal F$, and satisfies $N(v) = \min\{f(v) \mid f \in \mathcal F\}$ for every $v$. If $\mathcal F$ is empty, then $N(v) = \infty$ for every $v$.

## Depends on

- [Periodic-plus-finite abelian sandpiles on ℤ³](periodic-plus-finite-abelian-sandpiles-on-z3.md)

## Proof depends on

- [Legal toppling sequences topple no more than complete ones](legal-topplings-are-bounded-by-complete-ones.md)

## Proof sketch

A toppling sequence that topples each vertex finitely often leaves $S_0(v) + \nabla^2 N_a(v)$ chips on $v$ eventually, so it is complete exactly when $S_0 + \nabla^2 N_a < 6$ everywhere. For $f \in \mathcal F$ there is such a sequence toppling $v$ exactly $f(v)$ times, so $N \le f$ by the [comparison of legal and complete sequences](legal-topplings-are-bounded-by-complete-ones.md); then a legal complete sequence topples each vertex finitely often and $N \in \mathcal F$. If $\mathcal F$ is empty, $N$ is not finite everywhere, and it is infinite everywhere because a vertex with infinitely many neighbouring topplings receives infinitely many chips and must itself topple infinitely often (Lemma 9 of the source).

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); numbering of arXiv:1508.00161v2: Appendix A.2, the definition of the graph Laplacian, Lemma 8 and its proof, and Lemma 9 (stated there for connected undirected graphs of finite degree; here on $\mathbb{Z}^3$, where every vertex has degree $6$).
