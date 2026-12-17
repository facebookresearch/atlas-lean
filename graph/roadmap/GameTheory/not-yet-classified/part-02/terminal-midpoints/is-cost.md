# Terminal-normalized midpoint costs

In a directed game graph, $S(v)$ is the finite
set of positions available from $v$. A cost assigns real numbers in $[0,1]$ to vertices,
with cost zero at the blue terminal and one at the red terminal. At every other position
there are successors attaining the lowest and highest costs, and their arithmetic mean is
the cost of that position. No equation is imposed on moves out of a terminal.

## Sources

- A. J. Lazarus, D. E. Loeb, J. G. Propp and D. Ullman, [*Richman Games*](https://arxiv.org/pdf/math/9502222), arXiv:math/9502222v1 (9 February 1995), §2, definition preceding Theorem 1, p. 4.
