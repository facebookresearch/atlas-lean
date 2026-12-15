# A small accepting cover for sparse disjointness

Let both players hold $k$-element
subsets of an $n$-element universe. There is a list of at most
$\lfloor 2^{2k}\ln(\binom nk^2)\rfloor+1$ separators. A pair is disjoint exactly when some
separator contains the first input and its complement contains the second. Each separator
therefore specifies a single accepting rectangle.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
