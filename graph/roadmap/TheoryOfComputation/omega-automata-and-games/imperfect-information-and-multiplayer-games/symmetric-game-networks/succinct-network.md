# Succinct symmetric game networks

A succinct network describes a family of finite games using one finite local arena with state set $S$, $k$ named neighbor positions, an observation template and an LTL objective template. The authors give arithmetic expressions as an example of symbolic neighbor descriptions. For each admissible population size $n\geq k$, a symbolic neighbor function $\alpha_j(n)$ sends a player $i\in[n]$ to its $j$th neighbor. In a configuration $t$ the data available to the observation template are the ordered $k$-tuple of those neighbors’ states and the counts $c_s(t)$ of players in each $s\in S$. Two configurations are indistinguishable to $i$ precisely when their two data records are equivalent under the template. For example, the ring used in the tape simulation observes the left neighbor, self and right neighbor, in order, with no count information.

An objective atom may test a proposition at a named neighbor, or compare $c_s$ or $c_s-c_{s'}$ with a natural constant using $<,\leq,=,\geq,>$. Substituting each player's neighbors in the formula gives its objective. The resulting objectives must respect observations and each instantiated game must admit a symmetric representation.

A designated start is a family of tuples $\gamma_n\in S^n$. Section 5 gives one presentation: an ordered list of pairs $(s_j,b_j)$ with $s_j\in S$ and Boolean tests $b_j(n,i)$. The initial state $\gamma_n(i)$ is $s_j$ for the first true test; an identically true test ensures that a state is always selected. This describes the semantics of the initial configurations, not the space needed to evaluate an arbitrary test.

## Depends on

- [Symmetric representations of a game network](symmetric-representation.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §5, before §5.1 (data, semantics and initial configurations); §5.1 (three-position ring).
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, Remark 5 (size-independent observation templates).
