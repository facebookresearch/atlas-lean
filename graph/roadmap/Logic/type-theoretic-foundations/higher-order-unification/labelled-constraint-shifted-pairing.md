# Solving the labelled constraint is equivalent to shifted pairing

Use the automata $A_{\mathrm{mv}},A_{\mathrm{id}}$, the systems $\Pi_1,\Pi_2$, and the binary symbol $\bullet$ of the fixed labelled ground-rule family. For either automaton $A$, its state constants form a finite set $Q$ disjoint from its input signature $\Sigma$, and its unique accepting state is $q\in Q$. Its transition system $R$ consists of ground rules $f(q_1,\ldots,q_n)\to q'$ with $f\in\Sigma$ of arity $n\geq 0$ and $q_1,\ldots,q_n,q'\in Q$. Write $T(A)$ for the ground terms over $\Sigma$ that reduce to $q$ by zero or more steps in $R$. For every ground $t_{\mathrm{id}}$ over $\Sigma_{\mathrm{id}}$, the family's constraint $(R_u,s_{t_{\mathrm{id}}},t)$ is solvable if and only if there exist $u\in T(A_{\mathrm{mv}})$ and $v\in T(A_{\mathrm{id}})$ such that

$$
u\to_{\Pi_1}^*v\quad\text{and}\quad t_{\mathrm{id}}\bullet u\to_{\Pi_2}^*v.
$$

Here each starred arrow allows a finite sequence of zero or more ground rule applications at subterms.

## Depends on

- [The labelled ground-rule family used in rigid reachability](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)

## Proof depends on

- [Constant relabeling preserves the shifted-pairing tests](relabelled-shifted-pairing-reachability.md)
- [The labelled constraint separates into twelve subsystem constraints](labelled-constraint-subsystem-separation.md)

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid Reachability", Advances in Computing Science (ASIAN 98), LNCS 1538, Springer, 1998, doi:10.1007/3-540-49366-2_2, Section 2, Finite Tree Automata; Section 3.2, Lemma 4.
