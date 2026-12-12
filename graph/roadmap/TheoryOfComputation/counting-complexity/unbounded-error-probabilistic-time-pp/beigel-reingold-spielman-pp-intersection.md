# Beigel–Reingold–Spielman: PP is closed under intersection

Beigel, Reingold and Spielman settled a long-open closure question by proving that the class PP is closed under intersection, using rational functions that approximate the sign of a ratio.

**Theorem (Beigel–Reingold–Spielman, 1995).** If $L_1, L_2 \in \mathrm{PP}$ then $L_1 \cap L_2 \in \mathrm{PP}$ and $L_1 \cup L_2 \in \mathrm{PP}$. More generally, $\mathrm{PP}$ is closed under polynomial-time truth-table reductions that make $O(\log n)$ queries.

## Expansion

Write the acceptance condition of $L_i$ as $g_i(x) > 0$ for GapP functions $g_i$. The authors construct low-degree rational functions $r(a,b)$ whose sign agrees with $\mathrm{sign}(a) \wedge \mathrm{sign}(b)$ for all integers $a, b$ of bounded magnitude, using Newman's rational approximation of $|x|$. Since GapP is closed under sums and products of polynomially many terms, the numerator of $r(g_1, g_2)$ times a positive denominator is again in GapP, giving a PP machine for the intersection. Closure of $\mathrm{PP}$ under polynomial-time truth-table reductions with an unrestricted (polynomial) number of queries is a later theorem of Fortnow and Reingold and is not part of this page.

Key unstated prerequisites needed before this node is ready for formalization:

- GapP closure under polynomial sums and products.
- Newman's rational approximation to the absolute value function on $[-1,1]$.

## Depends on

- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Proof depends on

- [Probabilistic polynomial time with unbounded error](../../complexity-classes/time-and-space-complexity-classes/pp.md)

## Sources

- R. Beigel, N. Reingold and D. Spielman, "PP is closed under intersection", Journal of Computer and System Sciences 50(2) (1995), 191–202, [doi:10.1006/jcss.1995.1017](https://doi.org/10.1006/jcss.1995.1017) (main theorem, stated in the abstract and Section 1).
