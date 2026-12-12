# One-terminal word equations with length constraints are NP-complete

If only one constant letter occurs in the equations, conjunctions and disjunctions of word equations together with linear length constraints have an NP-complete satisfiability problem over any alphabet with at least two letters.

Let $A$ be a finite alphabet of constants with at least two letters (the standing convention of the source), $a \in A$ one fixed letter, and $X$ a set of variables. Consider quantifier-free *positive* formulas built with $\wedge$ and $\vee$ from word equations $U = V$ with $U, V \in (X \cup \{a\})^*$, so that the same letter $a$ is the only constant occurring anywhere in the formula ($A$ may contain further letters), together with a set $\theta$ of linear length constraints, a system of linear equations with integer coefficients in the lengths $|x|$, written in binary. A solution is an assignment $h : X \to A^*$, empty words allowed, satisfying the formula and $\theta$. Deciding whether such a formula with length constraints has a solution in $A^*$ is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [Satisfiability of positive one-terminal formulas with length constraints is in NP](one-terminal-positive-formulas-in-np.md), and [SAT reduces to satisfiability of positive one-terminal formulas with length constraints](sat-reduces-to-one-terminal-positive-formulas.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md)
- [NP-complete decision problems](../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Satisfiability of positive one-terminal formulas with length constraints is in NP](one-terminal-positive-formulas-in-np.md)
- [SAT reduces to satisfiability of positive one-terminal formulas with length constraints](sat-reduces-to-one-terminal-positive-formulas.md)
- [Cook–Levin theorem](../../np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Remarks

With negated equations allowed, deciding one-terminal formulas with length constraints over an alphabet with at least two letters is at least as hard as deciding word equations with linear length constraints: [Negation reduces length constraints to one-terminal equations](negation-reduces-length-to-one-terminal.md).

## Sources

- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Proposition 4 (statement) and Section 2 (linear length constraints as systems of linear Diophantine equations).
- Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Extended Word Equations: The Boundary Between Decidability and Undecidability", arXiv:1802.00523v1, 2018 (extended version), Theorem 5.1 and its proof (the length equation, the reduction to linear Diophantine systems, NP membership via Papadimitriou's bound, and NP-hardness via integer linear programming).
