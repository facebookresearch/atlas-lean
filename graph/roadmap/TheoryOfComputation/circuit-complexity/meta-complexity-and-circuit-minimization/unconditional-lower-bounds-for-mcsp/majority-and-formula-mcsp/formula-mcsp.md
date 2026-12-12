# The minimum formula size decision problem

Fix an integer $d\ge 2$. The language $(\mathrm{AC}^0_d)\text{-}\mathrm{MCSP}$ consists of the pairs $(T,s)$, with $T$ a binary string and $s$ a natural number, for which $T$ is the truth table of a Boolean function $f$ and $L_d(f)\le s$. Here $L_d$ counts the least number of input leaves in a depth-$d$ formula, with either output-gate type allowed. A string that is not a truth table gives no member of the language.

## Depends on

- [Truth tables](../../../minimum-circuit-size-problem/truth-table.md)
- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)

## Proof depends on

None (definition).

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, Definition 2.1, p. 34:12.
