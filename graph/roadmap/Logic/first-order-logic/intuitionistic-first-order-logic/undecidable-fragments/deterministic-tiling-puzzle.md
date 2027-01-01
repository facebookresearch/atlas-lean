# Deterministic tiling puzzles

A **deterministic tiling puzzle** is a quadruple $G = \langle T, R, E, \mathit{ok}\rangle$, where $T$ is a finite set of tiles, $R : T^4 \to T$ is a function, and $E$ and $\mathit{ok}$ are two distinct tiles of $T$. It determines a unique tiling $G^\ast : \mathbb N \times \mathbb N \to T$, where $\mathbb N = \{0, 1, 2, \dots\}$, by the following rules:

- $G^\ast(m, n) = E$ whenever $m = 0$ or $n = 0$;
- for all $m, n \in \mathbb N$,

    $$
    G^\ast(m + 1, n + 1) = R\bigl(G^\ast(m, n + 1),\, G^\ast(m, n),\, G^\ast(m + 1, n),\, G^\ast(m + 2, n)\bigr).
    $$

So the tile $E$ fills the bottom row and the leftmost column, and every other tile is computed from the tile to its left and the three tiles below it: below-left, directly below and below-right. The puzzle $G$ is **solvable** when $G^\ast(m, n) = \mathit{ok}$ for some $m, n \in \mathbb N$.

## Depends on

No page: the statement is self-contained.

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 3.1 and Figure 2 (pp. 7–8 of arXiv:1610.02675v3).
