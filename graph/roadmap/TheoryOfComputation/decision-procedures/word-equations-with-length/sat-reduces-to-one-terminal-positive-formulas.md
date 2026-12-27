# SAT reduces to satisfiability of positive one-terminal formulas with length constraints

For each finite alphabet $A$ with at least two letters and each letter $a \in A$, the SAT decision problem has a polynomial-time many-one reduction to the [satisfiability problem for positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md) over $A$ and $a$.

## Depends on

- [Positive one-terminal formulas with length constraints](one-terminal-positive-formulas.md)
- [SAT as a decision problem](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [SAT reduces to 0-1 INTEGER PROGRAMMING FEASIBILITY](../../np-completeness/number-and-packing-problems/0-1-integer-programming/sat-dec-poly-many-one-red-zero-one-ilp.md)
- [Transitivity of polynomial-time many-one reductions](../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Expansion

The source obtains hardness from integer linear programming: it expresses linear inequalities between lengths with the help of fresh variables, so that the standard reduction from 3SAT to integer linear programming applies. Written out for 0-1 integer programming feasibility: for an instance with variables $z_1, \dots, z_k$ and integer linear constraints, use string variables $x_j$ with $|x_j| = z_j$, impose $0 \le |x_j| \le 1$ by $|x_j| + |s_j| = 1$ with fresh variables $s_j$, and turn each inequality $\sum_j c_j z_j \le d$ into the equation $\sum_j c_j |x_j| + |t| = d$ with a fresh variable $t$. Together with the trivial equation $a = a$ this is an instance whose solutions correspond to feasible 0-1 points, since any natural numbers $\ell_x$ are the lengths of the words $h(x) = a^{\ell_x}$, and it is computed in polynomial time. Composed with the reduction from SAT to 0-1 integer programming feasibility, it reduces SAT to this problem.

## Sources

- Joel D. Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Word Equations: Decidable and Undecidable Theories", Reachability Problems (RP 2018), LNCS 11123, pp. 15–29, 2018, <https://doi.org/10.1007/978-3-030-00250-3_2>, Proposition 4 (statement of NP-completeness, whose hardness half this reduction gives).
- Joel Day, Vijay Ganesh, Paul He, Florin Manea and Dirk Nowotka, "The Satisfiability of Extended Word Equations: The Boundary Between Decidability and Undecidability", arXiv:1802.00523v1, 2018 (extended version), proof of Theorem 5.1 (linear length constraints turned into inequalities, and the standard reduction from 3SAT to integer linear programming). The reduction above uses the 0-1 version and is written out here.
