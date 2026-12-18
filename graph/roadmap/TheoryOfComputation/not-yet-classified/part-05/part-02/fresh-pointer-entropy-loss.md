# A fresh pointer with bounded entropy loss

A nonempty family $F$ of tables from
$n>0$ positions to an alphabet of size $q>0$ represents the inputs still possible after a
transcript. Sample a table uniformly from $F$. The entropy loss at a coordinate is the
uniform alphabet entropy $\log_2 q$ minus the marginal entropy there, in bits. Write
$B=n\log_2 q-\log_2|F|$. Suppose at most $n/16$ positions have been visited, and the law
of the next position has total variation distance at most $1/4$ from uniform. Some unvisited
position then has entropy loss at most $4B/n$ and next-position probability at least $1/(2n)$.
This quantifies the choice of a coordinate without assuming that the remaining table entries
are independent.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
