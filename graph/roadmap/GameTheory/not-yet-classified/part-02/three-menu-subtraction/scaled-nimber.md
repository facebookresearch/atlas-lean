# Nimber for bounded removals in multiples of a fixed step

Choose a positive step $d$ and a natural cap $k$. From a heap of any natural size $n$ one
may remove $d,2d,\ldots,kd$, provided enough counters remain. Its value in normal play is
the Nim heap of size $\lfloor n/d\rfloor\bmod(k+1)$. In particular $k=0$ permits no moves.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' draft (13 December 2016), Exercise 1.4, p. 32, gives two particular menus. This formula for all positive steps and natural caps, including the empty menu, is proved here.
