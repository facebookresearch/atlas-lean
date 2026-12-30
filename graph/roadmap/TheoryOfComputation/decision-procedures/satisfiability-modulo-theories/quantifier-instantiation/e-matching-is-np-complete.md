# E-matching is NP-complete

Consider the decision problem: given an [E-graph](e-graphs-and-the-abstract-matching-procedure.md) $(E, T)$, a pattern $p$ and a represented term $t \in T$, is there a substitution that E-matches $p$ with $t$?

This problem is [NP-complete](../../../complexity-classes/mahaney-s-theorem/npcomplete.md). It is NP-hard already for one fixed E-graph and one fixed term, with only the pattern in the input: for constants $0$ and $1$ and symbols $d$, $a$ and $h$ of arity $1$, $2$ and $3$, the set

$$
E = \{\, h(1, 0, 0) = 1, \ h(0, 1, 0) = 1, \ h(0, 0, 1) = 1, \ a(1, 1) = 1, \ d(0) = 1, \ d(1) = 0 \,\},
$$

the set $T$ of the subterms of the terms in $E$, and $t = 1$.

## Depends on

- [E-graphs, E-matching and the abstract matching procedure](e-graphs-and-the-abstract-matching-procedure.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [The abstract matching procedure is sound and complete up to congruence](the-matching-procedure-is-sound-and-complete.md), for membership in NP
- [Ground terms that are equal to a represented term of an E-graph](ground-terms-equal-to-a-represented-term.md), for hardness
- [Congruence closure by union-find](../congruence-closure-by-union-find.md), for the test whether $E \models \beta(p) = t$: it is applied to $E$ together with the trivial equations $s = s$ for the subterms $s$ of $\beta(p)$ and $t$, with applications in curried form
- [1-IN-3-SAT is NP-complete](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/1-in-3-sat/one-in-three-sat-np-complete.md), for hardness
- [NP-hardness transfers along reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Expansion

A good expansion gives the reduction from 1-in-3-SAT, in which the pattern is the conjunction of the clauses of an instance and $d$ stands for negation, and the polynomial-time test for a given substitution.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 1 (not read; unverified), for the NP-hardness of E-matching.

The reduction with a fixed E-graph is derived here.
