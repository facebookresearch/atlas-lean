# Log-space many-one reductions are transitive

Log-space many-one reducibility is transitive: for any decision problems $L_1, L_2, L_3$, if $L_1$ is
log-space many-one reducible to $L_2$ and $L_2$ is log-space many-one reducible to $L_3$, then $L_1$ is
log-space many-one reducible to $L_3$.

## Depends on

- [Decision problems](../the-classes-p-np-and-conp/decision-problem.md)
- [Log-space many-one reductions](../time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Log-space computable functions](../time-and-space-complexity-classes/log-space-computable.md)
- [Halting space-bounded runs obey the configuration-count time bound](../containments-between-time-and-space-classes/runs-in-time-core-bound.md)

## Sources

- J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley, 1998 (author's electronic edition of 23 July 2008, <https://cs.brown.edu/people/jsavage/book/book.html>), Chapter 8, Definition 8.8.1 (p. 350) and Theorem 8.8.1 (pp. 350-351).
