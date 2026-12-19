# Formula MCSP on nonconstant truth tables

Fix an integer $d\ge 2$. Restrict the input to pairs $(T,s)$ where $s$ is a natural number and $T$ is a truth table containing both a zero and a one. Let $f$ be the nonconstant Boolean function represented by $T$. On this domain, $(\mathrm{AC}^0_d)\text{-}\mathrm{MCSP}$ accepts $(T,s)$ exactly when $L_d(f)\le s$: some depth-$d$ formula for $f$, with either output-gate type, has at most $s$ input leaves. This restriction assigns no answer to a constant table.

## Depends on

- [Truth tables](../../../minimum-circuit-size-problem/truth-table.md)
- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)

## Proof depends on

None (definition).

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Definition 2.1, p. 34:12.
