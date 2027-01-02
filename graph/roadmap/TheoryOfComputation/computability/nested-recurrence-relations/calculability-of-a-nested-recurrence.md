# Calculability of a nested recurrence

Let $R$ be an integer-valued sequence to be defined on $\mathbb N=\{0,1,2,\ldots\}$. The initial conditions form a finite partial map $I$ from $\mathbb N$ to $\mathbb Z$. At index $n$, if $I(n)$ is prescribed, use that value. Otherwise evaluate the right-hand side of the recurrence at $n$, evaluating the argument of each invocation of $R$ before making the invocation. A recurrence with separate cases, such as one that branches on the parity of $n$, uses only the right-hand side of the selected case.

The recurrence with these initial conditions is **calculable** if evaluation in increasing order of $n$ succeeds at every index. More precisely, at each unprescribed $n$, every invocation $R(j)$ needed to evaluate the selected right-hand side must have an integer argument satisfying $0\le j<n$; its value is then the one already obtained at $j$. A negative argument or an argument at least $n$ causes failure, even if the latter has a prescribed value. In particular, at an unprescribed index $0$, no invocation of $R$ is allowed. Prescribed values may be negative; it is the arguments of invocations, not their returned values, that must be nonnegative.

## Sources

- Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012. The abstract defines calculability, Section 1 defines a nested recurrence, and Section 5 gives a parity-dependent example and explicitly allows negative stored values after equation (5).
