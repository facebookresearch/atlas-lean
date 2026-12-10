# Bounded merge-width: bounded expansion and twin-width classes, and bounded flip-width

Bounded [merge-width](merge-width.md) contains the classes of bounded twin-width and of bounded expansion and is contained in bounded flip-width.

**Theorem (Dreier and Toruńczyk).**

1. Every graph class of bounded twin-width has bounded merge-width.
2. Every graph class of bounded expansion has bounded merge-width.
3. Every class of bounded merge-width has bounded [flip-width](flip-width.md).
4. If $\mathcal{C}$ has bounded merge-width and $\varphi(x, y)$ is a first-order formula, then the class $\{\varphi(G) : G \in \mathcal{C}\}$ of [interpretations](first-order-transduction-of-graph-classes.md) has bounded merge-width, where $\varphi(G)$ has vertex set $V(G)$ and an edge between distinct $u, v$ when $G \models \varphi(u, v) \vee \varphi(v, u)$.

In item 4 the source joins an unordered pair $\{u, v\}$ when $G \models \varphi(u, v)$, which is the same graph when $\varphi$ is symmetric; for an arbitrary $\varphi$ the symmetrized form above is obtained by applying the source's statement to the first-order formula $\varphi(x, y) \vee \varphi(y, x)$.

**Background remarks (not part of the statement).**

- Twin-width and bounded expansion are defined as on the [flip-width inclusion page](bounded-flip-width-contains-bounded-expansion-and-twin-width.md). For item 1, every graph $G$ of twin-width $d$ satisfies $\mathrm{mw}_r(G) \le 2 + \sum_{i=1}^{r} d^i$ for all $r, d \in \mathbb{N}$, witnessed by a construction sequence that follows a contraction sequence of $G$, and the conversion takes time $O_d(|V(G)|)$; for item 2, a total order with small weak colouring numbers converts into a construction sequence.
- Item 4 shows that classes of structurally bounded expansion have bounded merge-width; rephrased, if a class of bounded merge-width transduces a class $\mathcal{D}$, then $\mathcal{D}$ has bounded merge-width.
- The authors conjecture that the converse of item 3 holds, so that bounded merge-width and bounded flip-width would be the same class property. Construction sequences can be viewed as winning strategies of a specific form for the flipper in the flip-width game, so the converse would mean that whenever the flipper has a winning strategy it also has one of this form. The authors compare this with tree-width, where tree decompositions correspond to monotone winning strategies for the cops in the Cops and Robber game; the comparison is an analogy, not an ingredient of the conjecture.
- Nowhere dense classes have almost bounded merge-width: for each fixed $r$, every $n$-vertex graph of the class has radius-$r$ merge-width at most $n^{o(1)}$.

## Depends on

- [Merge-width](merge-width.md)
- [Flip-width](flip-width.md)
- [Classes of bounded expansion, clique-width or twin-width have bounded flip-width](bounded-flip-width-contains-bounded-expansion-and-twin-width.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Merge-width](merge-width.md)
- [Flip-width](flip-width.md)
- [Classes of bounded expansion, clique-width or twin-width have bounded flip-width](bounded-flip-width-contains-bounded-expansion-and-twin-width.md)

## Expansion

Items 1–4 and the nowhere dense statement are separate results for separate pages; almost bounded merge-width needs a definition page. The proofs use weak colouring numbers and the restrained flip sequences of Section 7 of the source.

## Sources

- J. Dreier and S. Toruńczyk, "Merge-width and first-order model checking", STOC 2025, 1944–1955, [doi:10.1145/3717823.3718259](https://doi.org/10.1145/3717823.3718259); read in the full version [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1) (25 February 2025, [PDF](https://arxiv.org/pdf/2502.18065v1) and TeX source), whose numbering is cited here: Section 1, Example 1.3 (from contraction sequences), Theorem 1.4, Theorem 1.6, Theorem 1.7 and the conjectured converse with the remark on monotone strategies, the comparison paragraph after Theorem 1.11 (conversion in time $O_d(|V(G)|)$), Theorem 1.12 with the transduction paragraph and Corollary 1.13 after it, the definition of almost bounded merge-width and Theorem 1.14; Section 7.1, Lemma 7.2 (p. 36; $\mathrm{mw}_r(G) \le 2 + d + \dots + d^r$ for every graph $G$ of twin-width $d$ and all $r, d \in \mathbb{N}$; Lemma 7.2 on p. 30 of [arXiv:2502.18065v2](https://arxiv.org/abs/2502.18065v2)); proofs in Sections 6–7.
