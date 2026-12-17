# Solvability of the labelled constraint is equivalent to shifted pairing

Use the fixed automata and ground rule sets of the labelled ground-rule family. For each $u\in T_{\Sigma_{\mathrm{id}}}$, the rigid reachability constraint $(R_u,s(u),t)$ has a solution if and only if there are accepted terms $v\in T(A_{\mathrm{mv}})$ and $w\in T(A_{\mathrm{id}})$ such that

$$
v\to_{\Pi_1}^*w \quad\text{and}\quad u\bullet v\to_{\Pi_2}^*w.
$$

Solutions are taken in the first-order language with the function symbols occurring in $R_u,s(u),t$ and the variables occurring in $s(u),t$. The symbol $\bullet$ is the binary symbol shared by the automata, and the two reductions use the original, unlabelled rule sets.

## Depends on

- [Rigid reachability problems](rigid-reachability-problems.md)
- [Finite bottom-up tree automata](bottom-up-tree-automaton.md)
- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)

## Proof depends on

- [Constant relabelling preserves the two shifted-pairing reductions](constant-labels-preserve-reductions.md)
- [Decomposition of the labelled rigid reachability constraint](labelled-constraint-decomposition.md)

## Sources

- H. Ganzinger, F. Jacquemard, and M. Veanes, “Rigid Reachability,” ASIAN (1998), [authors’ proceedings copy](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf), §3.2, Lemma 4.
