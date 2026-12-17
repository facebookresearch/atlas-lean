# Generators for an ideal containing the variable

Let $I\subseteq R[[X]]$ be an ideal containing $X$, where $R$ is a commutative ring with identity. Let $c$ send a series to its constant coefficient, and $C$ send an element of $R$ to its constant series. If a set $S\subseteq R$ generates $c(I)$ as an ideal of $R$, then

$$I=(\{X\}\cup\{C(s):s\in S\})\quad\text{in } R[[X]].$$

There is no finiteness requirement on $S$, and $I$ need not be prime.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, Example (3.10), p. 12, for the sum of the variable ideal and an extended ideal of coefficients, and (1.9), p. 4, for recovery of ideals containing the kernel.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.eq_span_insert_X_of_X_mem_of_span_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Ideal.lean#L69 "PowerSeries.eq_span_insert_X_of_X_mem_of_span_eq").
