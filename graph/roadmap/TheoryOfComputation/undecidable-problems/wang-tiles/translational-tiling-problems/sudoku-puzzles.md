# Sudoku puzzles on an infinite strip

A Sudoku puzzle in the sense of Greenfeld and Tao fills the strip $\{0, \dots, N - 1\} \times \mathbb{Z}$ with digits so that the digits along every non-vertical line form an allowed pattern and every column agrees, after a permutation of residues, with a periodic pattern given by an initial condition.

Fix a natural number $N \ge 0$, called the *width*, and a nonempty finite set $\Sigma$ of *digits*. Cells are the elements of the *board* $B = \{0, \dots, N - 1\} \times \mathbb{Z}$; its *columns* are the sets $\{n\} \times \mathbb{Z}$, and for $j, i \in \mathbb{Z}$ the *non-vertical line* of slope $j$ and intercept $i$ is $\ell_{j,i} = \{(n, jn + i) : 0 \le n \le N - 1\}$.

- A *Sudoku rule* of width $N$ and digit set $\Sigma$ is a set $S$ of functions $\{0, \dots, N - 1\} \to \Sigma$.
- An *$S$-Sudoku solution* is a map $F \colon B \to \Sigma$ such that for all $j, i \in \mathbb{Z}$ the function $n \mapsto F(n, jn + i)$ belongs to $S$.
- An *initial condition* of period $q \ge 1$ is a set $C \subseteq (\mathbb{Z}/q\mathbb{Z}) \times \Sigma$. An $S$-Sudoku solution $F$ *obeys* $C$ if for every $n \in \{0, \dots, N - 1\}$ there is a permutation $\sigma_n$ of $\mathbb{Z}/q\mathbb{Z}$ with $(\sigma_n(m \bmod q), F(n, m)) \in C$ for all $m \in \mathbb{Z}$.
- The *$(S, C)$-Sudoku puzzle has a solution* if some $S$-Sudoku solution obeys $C$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 3.1 (pp. 11–12), in the numbering of that version, which generalizes the Sudoku puzzles of Greenfeld and Tao's earlier construction of an aperiodic translational monotile.
