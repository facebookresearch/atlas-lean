# Recurrent tiling problem

Fix a finite set $T = \{t_0, \dots, t_s\}$ of tile types with $s \geq 0$ and a designated type $t_0 \in T$. Each $t \in T$ is a quadruple $(\textit{left}(t), \textit{right}(t), \textit{up}(t), \textit{down}(t))$ of edge colours, with an unlimited supply of $1 \times 1$ tiles of each type in fixed orientation. Let $\mathbb N$ include $0$.

A tiling is a function $f: \mathbb N \times \mathbb N \to T$ such that for every $n, m \in \mathbb N$,

$$(T_1) \quad \textit{right}(f(n,m)) = \textit{left}(f(n+1,m));$$

$$(T_2) \quad \textit{up}(f(n,m)) = \textit{down}(f(n,m+1)).$$

A tiling $f$ is recurrent when $t_0$ occurs infinitely often in the leftmost column $n = 0$, that is,

$$(T_3) \quad \{m \in \mathbb N : f(0,m) = t_0\} \text{ is infinite}.$$

The recurrent tiling problem asks, given $T$ and $t_0$, whether a recurrent tiling satisfying ($T_1$) through ($T_3$) exists.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Rybakov and D. Shkatov, "Algorithmic properties of first-order modal logics of linear Kripke frames in restricted languages", *Journal of Logic and Computation* 31(5):1266–1288, 2021, doi:10.1093/logcom/exab030; read as arXiv:2105.11811v1, <https://arxiv.org/abs/2105.11811v1>, whose numbering is used here: Section 3.1.
