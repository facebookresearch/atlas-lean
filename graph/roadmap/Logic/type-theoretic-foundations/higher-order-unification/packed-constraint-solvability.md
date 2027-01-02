# The packed constraint is solvable exactly when the paired reductions exist

Let $A_{\mathrm{mv}}$ and $A_{\mathrm{id}}$ be the fixed bottom-up tree automata of the labelled construction, with input signatures $\Sigma_{\mathrm{mv}}$ and $\Sigma_{\mathrm{id}}$, respectively. Each automaton has finitely many state constants disjoint from its input signature, finitely many transition rules $g(q_1,\ldots,q_n)\to q$ with $g$ an input symbol of arity $n\geq 0$ and $q_1,\ldots,q_n,q$ states, and a single final state. Write $T(A)$ for the ground terms over the input signature of $A$ that reduce to its final state using its transition rules. Write $\to_R^*$ for zero or more directed rewrite steps with rule set $R$.

For every ground term $a$ over $\Sigma_{\mathrm{id}}$, the packed rigid reachability constraint $C(a)$, the triple of the [labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md) for the input term $a$, has a solution if and only if there are terms $s\in T(A_{\mathrm{mv}})$ and $v\in T(A_{\mathrm{id}})$ such that

$$
s\to_{\Pi_1}^*v \qquad\text{and}\qquad a\mathbin{\cdot}s\to_{\Pi_2}^*v,
$$

where $\Pi_1,\Pi_2$ are the two ground rule sets of the construction and $\mathbin{\cdot}$ is its shared binary symbol, written $\bullet$ on that page.

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

- [Renaming constants preserves the paired ground reductions](labelled-rewrite-equivalence.md)
- [Decomposition of the packed rigid reachability constraint](packed-constraint-decomposition.md)

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2, Section 2 (finite tree automata) and Section 3.2, Lemma 4.
