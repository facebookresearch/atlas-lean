# Non-uniform AC0 truth-table reductions

For languages $A$ and $B$ of binary strings, write $A\le_{\mathrm{tt}}^{\mathrm{AC}^0}B$ if a non-uniform family of constant-depth, polynomial-size Boolean oracle circuits decides $A$ with oracle $B$. The ordinary gates are those of $\mathrm{AC}^0$. Each oracle gate answers whether its input string belongs to $B$, and there is no directed path from one oracle gate to another. Thus none of the queries depends on the answer to any query.

## Depends on

- [Non-uniform AC0](../../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [Oracle gates and oracle circuits](../../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)

## Proof depends on

None (definition).

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §2, “Truth table reductions,” p. 34:12.
