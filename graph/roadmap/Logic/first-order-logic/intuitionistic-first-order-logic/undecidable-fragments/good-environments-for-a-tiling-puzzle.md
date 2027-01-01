# Coordinates and good environments for a tiling puzzle

Let $G = \langle T, R, E, \mathit{ok}\rangle$ be a [deterministic tiling puzzle](deterministic-tiling-puzzle.md), with its tiling $G^\ast$, and use the signature of the [formula of $G$](delta-2-formula-of-a-tiling-puzzle.md). For a set $\Theta$ of formulas, the **coordinates** that $\Theta$ gives to an object variable are the pairs in $\mathbb N \times \mathbb N$ obtained by induction on the pair:

- if $A(x)$ and $B(x)$ both lie in $\Theta$, then $x$ gets the coordinates $(0, 0)$;
- if $H(x, y) \in \Theta$ and $x$ gets the coordinates $(m, n)$, then $y$ gets $(m + 1, n)$;
- if $V(x, y) \in \Theta$ and $x$ gets the coordinates $(m, n)$, then $y$ gets $(m, n + 1)$.

A variable may get no coordinates, or more than one pair. A finite set $\Theta$ is **good** when each of its members is an atom $A(x)$, $B(x)$, $H(x, y)$, $V(x, y)$ or $T_0(x)$ for a tile $T_0 \in T$, each variable free in $\Theta$ gets a single pair of coordinates, and for each such variable $x$, with coordinates $(m, n)$:

- for every tile $T_0 \in T$, $T_0(x) \in \Theta$ exactly when $G^\ast(m, n) = T_0$;
- $B(x) \in \Theta$ exactly when $m = 0$;
- $A(x) \in \Theta$ exactly when $n = 0$.

## Depends on

- [Deterministic tiling puzzles](deterministic-tiling-puzzle.md)
- [The Δ₂ formula of a deterministic tiling puzzle](delta-2-formula-of-a-tiling-puzzle.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 4, the coordinates of variables and the good environments (p. 10 of arXiv:1610.02675v3).
