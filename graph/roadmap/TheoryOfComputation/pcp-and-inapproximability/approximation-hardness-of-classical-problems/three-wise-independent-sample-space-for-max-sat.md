# Oblivious MAX-E3SAT approximation from a three-wise independent sample space

The [affine assignment list](affine-assignment-list.md), computable in time polynomial in $n$ when $n$ is given in unary, sends $n \ge 1$ variables to fewer than $4n$ assignments of them, each of length $n$, and for any $k \le 3$ distinct variables and any $k$ bits, exactly a $2^{-k}$ fraction of the listed assignments takes those values on those variables. For every CNF formula over these variables whose clauses have at least $k \le 3$ distinct literals, one of the listed assignments satisfies at least a $1 - 2^{-k}$ fraction of the clauses. For every formula on these variables whose clauses each consist of exactly three distinct literals, one of the listed assignments satisfies at least $7/8$ of its clauses, and its MAX-3SAT objective value on that formula is at least $7/8$ of the number of clauses. The list does not depend on the formula. For $n = 4$ the list has $8$ assignments, and the all-false pattern on the $4$ variables occurs in exactly $1$ of them, a $1/8$ fraction. The [four-literal counterexample](four-literal-counterexample.md) formula has $8$ clauses, each with $4$ distinct literals on the $4$ variables, and every listed assignment satisfies exactly $7$ of them, fewer than $15/16$ of $8$.

## Expansion

Statement prerequisites:

- [The MAX-3SAT objective](../approximability-of-max-3sat/max3-satval.md)

## Sources

- N. Alon and J. H. Spencer, "The Probabilistic Method", 4th ed., Wiley, 2016.
