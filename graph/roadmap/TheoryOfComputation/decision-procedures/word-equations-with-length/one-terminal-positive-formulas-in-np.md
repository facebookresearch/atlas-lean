# Satisfiability of positive one-terminal formulas with length constraints is in NP

For each finite alphabet $A$ with at least two letters and each letter $a \in A$, the [satisfiability problem for positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md) over $A$ and $a$ belongs to NP: a yes-instance has a certificate of polynomial size checkable in polynomial time.

## Depends on

- [Positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP](../../np-completeness/number-and-packing-problems/linear-integer-and-quadratic-programming/non-negative-integer-solution-of-linear-equation/nonnegative-integer-solution-linear-equa-4.md)

## Expansion

*Reduction to arithmetic.* For a word $W \in (X \cup \{a\})^*$ and a variable $x$ write $|W|_x$ and $|W|_a$ for the numbers of occurrences of $x$ and of $a$ in $W$. Any solution $h$ of an equation $U = V$ over $X \cup \{a\}$ satisfies $|h(U)| = |h(V)|$, which is the length equation

$$\sum_{x} |U|_x\, |h(x)| + |U|_a = \sum_{x} |V|_x\, |h(x)| + |V|_a .$$

Conversely, if natural numbers $\ell_x$ satisfy this linear equation, then $h(x) = a^{\ell_x}$ solves $U = V$, because both sides become powers of $a$ of the same length. Hence a conjunction of such equations together with $\theta$ is satisfiable exactly when the linear system formed by the length equations and $\theta$ has a solution in natural numbers, and every solution can be replaced by one using only the letter $a$ with the same lengths.

*Membership in NP.* A positive formula is satisfiable exactly when one of the conjunctions of its disjunctive normal form is; the linear system of their length equations and $\theta$ is built in polynomial time, and solving systems of linear equations over the nonnegative integers is in NP, for which the source cites Papadimitriou. The source leaves implicit how to avoid writing out the normal form, which may be exponentially large: a nondeterministic algorithm traverses $\varphi$ and chooses one disjunct at each $\vee$, so that the equations collected form one conjunction of the normal form. The length equations of that conjunction and the equations of $\theta$, each written as $\sum_x c_x |x| = -c_0$, form an instance of NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS, for which a certificate of polynomial size is guessed and checked.

## Sources

- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Proposition 4 (statement of NP-completeness, whose membership half this is).
- Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Extended Word Equations: The Boundary Between Decidability and Undecidability", arXiv:1802.00523v1, 2018 (extended version), Theorem 5.1 and its proof (the length equation (3), solutions using only $a$, the reduction to linear Diophantine systems, the disjunctive normal form, and NP membership through the reference [27] below).
- Christos H. Papadimitriou, "On the complexity of integer programming", *Journal of the ACM* 28(4) (1981), 765–768, <https://doi.org/10.1145/322276.322287>, as the extended version cites it ([27]) for solving systems of linear equations over the nonnegative integers in NP.
