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

- Prove that in a nondegenerate bimatrix game the equilibria, counting the artificial equilibrium of the two zero vertices, split into equally many of index $+1$ and index $-1$ (Ickstadt, Theobald and von Stengel, 2025, §4, Theorem 2).
- Prove that two equilibrium vertices of a best-response polytope joined by an edge belong to equilibria of opposite index (Ickstadt, Theobald and von Stengel, 2025, Lemma 5).
- Prove that if $2k$ is the largest total size of two disjoint stable sets of equal size in the graph of a best-response polytope, the game has at most $2k$ equilibria (Ickstadt, Theobald and von Stengel, 2025, Theorem 3).
- Prove that for a nondegenerate $m\times n$ game with $m\ge2$ and positive payoff matrices, the equilibrium vertices on each facet of player 1's best-response polytope (the one in $\mathbb R^m$) lie in two disjoint stable sets of equal size of the facet's graph (Ickstadt, Theobald and von Stengel, 2025, §5, Theorem 4).
- Prove that every nondegenerate $5\times5$ game has at most $31$ Nash equilibria (Ickstadt, Theobald and von Stengel, 2025, Theorem 5, with the computer calculations of Theorems 6 and 7).
- Prove that for each $n$ there are nondegenerate $n\times n$ games with about $2.4^n/\sqrt n$ Nash equilibria, and a $6\times6$ game with $75$ (used without proof in Ickstadt, Theobald and von Stengel, 2025, §1, citing von Stengel, 1999, *New maximal numbers of equilibria in bimatrix games*).

## Sources

- C. Ickstadt, T. Theobald and B. von Stengel, "A stable-set bound and maximal numbers of Nash equilibria in bimatrix games", preprint (2024), abstract. <https://arxiv.org/abs/2411.12385>
- C. Ickstadt, T. Theobald and B. von Stengel, "A stable-set bound and maximal numbers of Nash equilibria in bimatrix games", arXiv:2411.12385v3 (2025), §1, §4 Theorem 2, §5 Lemma 5 and Theorems 3–4, §6 Theorems 5–7. <https://arxiv.org/abs/2411.12385v3>
