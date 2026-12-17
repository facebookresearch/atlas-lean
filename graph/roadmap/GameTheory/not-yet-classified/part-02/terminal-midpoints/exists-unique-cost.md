# The terminal midpoint equation has a unique cost vector

Take a finite directed graph
with distinct blue and red terminals. Assume every vertex has a directed path to at least one
of them; cycles and self-loops are allowed. There is exactly one cost in $[0,1]$ per vertex
with blue cost $0$, red cost $1$, and each nonterminal cost halfway between the smallest and
largest costs among its legal successors. This is the fair-coin update when one player chooses
a cheapest successor and the other a most expensive one.

## Sources

- A. J. Lazarus, D. E. Loeb, J. G. Propp and D. Ullman, [*Richman Games*](https://arxiv.org/pdf/math/9502222), arXiv:math/9502222v1 (9 February 1995), §2, Theorems 1 and 3, pp. 4–6 (cost equations).
