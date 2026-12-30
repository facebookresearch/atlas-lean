# The nondeterministic strong exponential time hypothesis

For a fixed integer $k\ge 3$, an input to $k$-UNSAT specifies a variable count $n$ and a CNF formula without duplicate clauses. A literal $(x,b)$ consists of a natural number $x<n$ and a Boolean polarity $b$. An assignment gives each of the $n$ variables a Boolean value, and the literal is true exactly when the value at $x$ is $b$. A clause is a list of at most $k$ literals read as a disjunction, and the formula is a list of clauses read as a conjunction. The question is whether the formula has no satisfying assignment. Time is measured in $n$, not in the length of the encoding.

The equivalent $k$-TAUT question is whether the negation is true under every assignment. To encode the negation as a DNF, keep $n$ and all variable indices, flip each polarity, read each clause as a conjunction and read the outer list as a disjunction. The resulting terms are distinct and have width at most $k$. An empty conjunction is true and an empty disjunction is false.

The **nondeterministic strong exponential time hypothesis** (NSETH) is the assertion

$$
\forall\varepsilon>0\;\exists k\ge 3,\qquad
k\text{-UNSAT}\notin\mathrm{NTIME}\bigl(2^{(1-\varepsilon)n}\bigr).
$$

Here $\mathrm{NTIME}(t)$ uses a word-RAM with nondeterministic bit choices. Every branch must halt within $O(1+t(n))$ steps. An unsatisfiable input must have an accepting branch and a satisfiable one must have none.

## Depends on

- [CNF clause](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfclause.md): variable indices and polarities.
- [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md): the list of clauses.
- [Satisfiability of a CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnfsat.md): the predicate negated in $k$-UNSAT.
- [DNF formula](../../circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/dnf.md): the dual list of terms.
- [Variable bound](../../circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/in-vars.md): every variable index is below $n$.
- [Width bound](../../circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/width-le.md): each clause or term has at most $k$ literals.
- [Nondeterministic certificates for oracle answers](certifying-oracle-answers.md): the decision-problem convention for $\mathrm{NTIME}$, not the two-sided requirement for certifying answers.

## Proof depends on

None; this is a definition.

## Sources

- M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider, "Nondeterministic extensions of the strong exponential time hypothesis and consequences for non-reducibility", *Proceedings of the 7th ACM Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 261–270, 2016, Section 1 and Section 5, [https://doi.org/10.1145/2840728.2840746](https://doi.org/10.1145/2840728.2840746).
