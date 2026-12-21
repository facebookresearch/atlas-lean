# One-way cost of membership in graph subspaces

One player holds an $h$ by $w$ matrix over the two-element field. The receiver holds a pair
of binary vectors $x,y$ of lengths $w,h$ and must decide whether $y=Mx$, that is, whether
the pair lies in the graph of the linear map. A single deterministic fixed-length message
of $b$ bits, sent by the matrix holder, suffices for all inputs exactly when $hw\le b$.
The receiver need not report the answer back. Zero input or output dimension is allowed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
