# Maximum number of Nash equilibria in bimatrix games

This node records a research direction: the sharp asymptotic growth, as n tends to infinity, of the largest number of Nash equilibria of a nondegenerate n × n bimatrix game.

## What would settle it

Prove an upper bound on the number of equilibria valid for every nondegenerate n × n game, and a family of nondegenerate games whose number of equilibria matches it asymptotically. Nondegeneracy is essential: degenerate games can have infinitely many equilibria. A small-n statement does not settle the asymptotic question.

## Depends on

- [Nondegenerate bimatrix game](bimatrix-games-and-the-lemke-howson-algorithm/is-nondegenerate.md)
- [Nash equilibrium of a bimatrix game](bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md)

## Status

No cited source poses this question in the form above; it is a research direction motivated by the cited results. This page does not certify the status or novelty of any particular formulation.

Ickstadt, Theobald and von Stengel recall the Quint–Shubik conjecture that a nondegenerate n × n game has at most 2ⁿ − 1 Nash equilibria, true for n ≤ 4 and false for n ≥ 6, and prove it for n = 5 through a stable-set bound for the graphs of the associated polytopes.

This page records a research direction and asserts no theorem or present-status certification.

## Expansion

For the next four steps assume a nondegenerate bimatrix game with bounded best-response polytopes. Include the artificial pair of zero vertices when counting indexed equilibria.

- Show that the index classes $+1$ and $-1$ have equal cardinality (Ickstadt, Theobald and von Stengel, 2025, §4, Theorem 2).
- In either polytope, consider vertices that occur in the indexed pairs. Show that an edge with both endpoints among these vertices joins opposite index classes (Ickstadt, Theobald and von Stengel, 2025, Lemma 5).
- Each index class therefore gives a stable set. If the largest possible union of two disjoint, equally large stable sets in the graph has size $2k$, deduce that the number of indexed pairs is at most $2k$ (Ickstadt, Theobald and von Stengel, 2025, Theorem 3).
- For an $m\times n$ game with $m\ge2$ and positive payoff matrices, consider any facet of player 1's best-response polytope in $\mathbb R^m$. Show that the equilibrium vertices on this facet lie in two disjoint stable sets of equal size in the facet graph (Ickstadt, Theobald and von Stengel, 2025, §5, Theorem 4).

For the counts of Nash equilibria below, exclude the artificial pair.

- Prove that every nondegenerate $5\times5$ game has at most $31$ Nash equilibria (Ickstadt, Theobald and von Stengel, 2025, Theorem 5, with the computer calculations of Theorems 6 and 7).
- Prove that there is a family of nondegenerate $n\times n$ games with $\Theta((1+\sqrt{2})^n/\sqrt n)$ Nash equilibria, and a $6\times6$ game with $75$ (used without proof in Ickstadt, Theobald and von Stengel, 2025, §1, citing von Stengel, 1999, *New maximal numbers of equilibria in bimatrix games*).

## Sources

- C. Ickstadt, T. Theobald and B. von Stengel, "A stable-set bound and maximal numbers of Nash equilibria in bimatrix games", preprint (2024), abstract. <https://arxiv.org/abs/2411.12385>
- C. Ickstadt, T. Theobald and B. von Stengel, "A stable-set bound and maximal numbers of Nash equilibria in bimatrix games", arXiv:2411.12385v3 (2025), §1, §4 Theorem 2, §5 Lemma 5 and Theorems 3–4, §6 Theorems 5–7. <https://arxiv.org/abs/2411.12385v3>
