# Calculability of a recurrence from initial conditions

Fix a recurrence for an integer-valued sequence $A$ indexed by the nonnegative integers, and prescribe $A(n)$ at finitely many indices. The recurrence is *calculable* from these initial conditions if for every $n\geq 0$, either $A(n)$ is prescribed, or evaluating its defining expression invokes $A$ only at indices in $\{0,1,\ldots,n-1\}$. The restriction is on the arguments of the calls, not on the values returned.

## Depends on

This node has no prerequisites.

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: abstract (definition of calculability); [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §5, equation (5) and the observation about negative values.
