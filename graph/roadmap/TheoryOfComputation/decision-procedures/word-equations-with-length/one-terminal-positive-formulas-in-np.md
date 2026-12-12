# Satisfiability of positive one-terminal formulas with length constraints is in NP

For each finite alphabet $A$ with at least two letters and each letter $a \in A$, the [satisfiability problem for positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md) over $A$ and $a$ belongs to NP: a yes-instance, a positive one-terminal formula $\varphi$ with a system $\theta$ of linear length constraints written in binary that has a solution in $A^*$, has a certificate of polynomial size checkable in polynomial time.

## Depends on

- [Positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [INTEGER PROGRAMMING belongs to NP](../../np-completeness/number-and-packing-problems/linear-integer-and-quadratic-programming/integer-programming/integer-programming-mem-np.md)

## Expansion

*Reduction to arithmetic.* For a word $W \in (X \cup \{a\})^*$ and a variable $x$ write $|W|_x$ and $|W|_a$ for the numbers of occurrences of $x$ and of $a$ in $W$. Any solution $h$ of an equation $U = V$ over $X \cup \{a\}$ satisfies $|h(U)| = |h(V)|$, which is the length equation

$$\sum_{x} |U|_x\, |h(x)| + |U|_a = \sum_{x} |V|_x\, |h(x)| + |V|_a .$$

Conversely, if natural numbers $\ell_x$ satisfy this linear equation, then $h(x) = a^{\ell_x}$ solves $U = V$, because both sides become powers of $a$ of the same length. Hence a conjunction of such equations together with $\theta$ is satisfiable exactly when the linear system formed by the length equations and $\theta$ has a solution in natural numbers, and every solution can be replaced by one using only the letter $a$ with the same lengths.

*Membership in NP.* A positive formula is satisfiable exactly when one of the conjunctions of its disjunctive normal form is. A nondeterministic algorithm traverses $\varphi$, choosing one disjunct at each $\vee$; the equations collected form one conjunction of the disjunctive normal form, without writing out that normal form, which may be exponentially large. The linear system of their length equations and $\theta$ is built in polynomial time, and the algorithm then needs a solution of it in natural numbers. The source cites Papadimitriou for solving systems of linear equations over the nonnegative integers in NP; such a system is an instance of INTEGER PROGRAMMING once each equation is written as two inequalities and the inequalities $|x| \ge 0$ are added, so a certificate of polynomial size for it is guessed and checked.

## Sources

- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Proposition 4 (statement of NP-completeness, whose membership half this is).
- Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Extended Word Equations: The Boundary Between Decidability and Undecidability", arXiv:1802.00523v1, 2018 (extended version), Theorem 5.1 and its proof (the length equation (3), solutions using only $a$, the reduction to linear Diophantine systems, the disjunctive normal form, and NP membership through the reference [27] below).
- Christos H. Papadimitriou, "On the complexity of integer programming", *Journal of the ACM* 28(4) (1981), 765–768, <https://doi.org/10.1145/322276.322287>, as the extended version cites it ([27]) for solving systems of linear equations over the nonnegative integers in NP.
