# Independence of event families relative to a kernel

For a kernel $P:X\to Y$ and a measure $\mu$ on $X$, two families of subsets of $Y$ are independent relative to $(P,\mu)$ if for each event $A$ from the first and $B$ from the second, $P(x,A\cap B)=P(x,A)P(x,B)$ for $\mu$-almost every $x$, where $P(x,A)$ means the mass of event $A$ at input $x$.

## Idea

The exceptional set is allowed to depend on the pair of events: one tests each pair before discarding the null inputs for that test.

## Statements

- [Factorization for a pair of event families](factorization-for-a-pair-of-event-families.md) (`ProbabilityTheory.Kernel.IndepSets`)
