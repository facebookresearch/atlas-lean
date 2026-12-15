# Tiling with a fixed origin and an eventually constant left column

A tile is a $1 \times 1$ square with fixed orientation. Each edge of a tile carries a color from a countable palette; colors may be taken as natural numbers or words in a finite alphabet. A tile type specifies a color for each edge. For a tile type $t$, write $L(t)$, $R(t)$, $U(t)$ and $D(t)$ for the colors of the left, right, top and bottom edges.

Let $T$ be a non-empty set of tile types. A $T$-tiling is a function $f \colon \mathbb{N} \times \mathbb{N} \to T$, where $\mathbb{N} = \{0, 1, 2, \dots\}$. A $T$-tiling satisfies (T1) when edge colors of horizontally adjacent tiles match, that is for all $i, j \in \mathbb{N}$,

$$
R(f(i, j)) = L(f(i+1, j)).
$$

It satisfies (T2) when edge colors of vertically adjacent tiles match, that is for all $i, j \in \mathbb{N}$,

$$
U(f(i, j)) = D(f(i, j+1)).
$$

Let $T = \{t_0, t_1, \dots, t_n\}$ for some $n \ge 1$, with distinguished tile types $t_0$ and $t_1$. A $T$-tiling $f$ satisfies (T3) when

$$
f(0, 0) = t_0.
$$

It satisfies (T4) when there exists $j^\ast \in \mathbb{N}^+$ such that for every $j \in \mathbb{N}$,

$$
f(0, j^\ast + j) = t_1,
$$

where $\mathbb{N}^+ = \{1, 2, \dots\}$.

The tiling problem with a fixed origin and an eventually constant left column is the following decision problem: given $T = \{t_0, t_1, \dots, t_n\}$, does there exist a $T$-tiling satisfying (T1), (T2), (T3) and (T4).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, doi:10.1016/j.apal.2026.103811; read as arXiv:2505.00531v2, <https://arxiv.org/abs/2505.00531v2>: Section 3 and Section 7 of arXiv:2505.00531v2.
