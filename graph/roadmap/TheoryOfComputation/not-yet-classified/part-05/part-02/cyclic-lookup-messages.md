# Two simultaneous messages for lookup at the sum of cyclic addresses

For $n>0$, let $x$ be a cyclic table of $n$ bits. In the three-player forehead model one
sender sees $j,x$, the other sees $i,x$, and the receiver sees $i,j$. The first can send a
word of $\lfloor n/2\rfloor$ bits and the second just one bit, without seeing each other's
messages, so that the receiver always reconstructs $x_{i+j\bmod n}$. This includes odd
and even table lengths and requires no shared random seed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
