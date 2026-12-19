# Optimal total volume tends to the volume of the rectangle

For a finite list of nonnegative side lengths $L_i$, the volume summed over a smallest
axis-aligned open-cube cover of common side $s$ tends to $\prod_i L_i$ as $s\downarrow 0$.
By `least_count`, such a cover has $\prod_i(\lfloor L_i/s\rfloor+1)$ cubes. The summation counts
overlapping parts once for each cube that contains them.

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.3, Exercise 10.3.8, p. 115, asks for one nearly optimal cover. The limit over all positive cube sides and use of the minimum cardinality are derived here.
