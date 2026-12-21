# Exact message budget for one-way approximate comparison

Alice and Bob hold integers from zero through $n-1$, and Bob wants to know whether his
integer is smaller than Alice's. Alice may send one of $m$ messages. There is a deterministic
encoder and decoder with at most $e$ wrong column answers for each possible row if and only
if $n\le m(2e+1)$. For nonempty input sets and uniform Bob input, the error bound applies
conditionally on every Alice input. The decoder need not itself be a comparison rule.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
