# Periodic tilings on every common multiple torus

Let $f:\mathbb N^2\to C$ tile the natural-number grid for a grid tiling system $(C,H,V)$. Suppose $m,n\ge1$ are a horizontal and a vertical period of $f$, respectively. For every $s\ge1$ divisible by both $m$ and $n$, there is exactly one tiling $T_s$ of the square torus of side $s$ satisfying

$$
T_s(i\bmod s,j\bmod s)=f(i,j)\qquad(i,j\in\mathbb N).
$$

Conversely a tiling of that torus pulled back by coordinatewise reduction has $s$ as a period in both directions. These periods need not be least periods.

## Depends on

- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)
- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)
- [Domino systems on square tori](../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Proof depends on

- For fixed integer $s>0$, every natural number is uniquely $qs+r$ with integers $q\ge0$ and $0\le r<s$. Reduction modulo $s$ sends an ordinary successor to a cyclic successor.
- Repeated translation by a period preserves a function, by induction on the number of translations.

## Expansion

Check the orientation of the two successor relations against the source. Restrict to the least nonnegative representatives and check the last row and column, including the loops for $s=1$.

## Sources

- E. Grädel, *On the restraining power of guards*, DOI 10.2307/2586808, for the grid reduction. The formulation here follows directly from the tiling and guard conditions.
