# Error propagation for a random pointer lookup

Let both address sets be finite, with a nonempty current address set. At a fixed history the
current address has law $p$, and a fresh table, independent of the address, has nonnegative
row probabilities $K_i$ summing to one. Suppose the probability of every address event under
$p$ differs from uniform by at most $e$. Suppose also that any two table rows differ by at
most $r$ on every next-address event, and row $i$ differs from uniform by at most $b_i$ on
every event. After lookup the probability of any event differs from uniform by at most
$re+\mathbb E_i b_i$, averaging over uniform addresses. No independence among different
entries of the fresh table is needed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
