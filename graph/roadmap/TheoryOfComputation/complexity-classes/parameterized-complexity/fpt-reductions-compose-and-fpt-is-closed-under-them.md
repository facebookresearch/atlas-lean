# FPT-reductions compose, and FPT is closed under FPT-reductions

Let $P$, $Q$ and $S$ be parameterized problems.

1. If $P$ FPT-reduces to $Q$ and $Q$ FPT-reduces to $S$, then $P$ FPT-reduces to $S$.
2. If $P$ FPT-reduces to $Q$ and $Q$ is fixed-parameter tractable, then $P$ is fixed-parameter tractable.

## Depends on

- [Parameterized problems](param-problem.md)
- [FPT-reductions](fptreduces.md)
- [Fixed-parameter tractable problems](fpt.md)

## Proof depends on

None.

## Sources

- M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk and S. Saurabh, *Parameterized Algorithms*, Springer, 2015; the authors' free copy at <https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf>, Definition 13.1 and Theorem 13.2 (p. 424) and Theorem 13.3 (p. 426).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, the closure of FPT under FPT-reductions after the definition of FPT-reductions (p. 114), and Exercise 2.10 (p. 142).
