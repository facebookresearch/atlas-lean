# Fixed-variable quadratic satisfiability is in P

For every fixed bound on the number of distinct variables, satisfiability of ordinary quadratic word equations is decidable in polynomial time; the polynomial, including its degree, may depend on the fixed bound.

Fix $V \in \mathbb{N}$ before the input is chosen. There are a deterministic algorithm $A_V$ and a polynomial $p_V$ such that $A_V$ decides, in time at most $p_V(N)$, whether an encoded input equation $\alpha = \beta$ has a solution, where $N$ is the encoded input size. Write $n = |\alpha\beta|$ for the number of symbols in the equation. The input is required to satisfy:

- $\alpha,\beta \in (X \cup \Sigma)^*$ for an alphabet of constants $\Sigma$ with at least two letters;
- the equation is quadratic, so each variable occurs at most twice in $\alpha\beta$ in total; and
- $|\mathrm{var}(\alpha\beta)| \le V$, counting distinct variable symbols whether they occur once or twice.

Solutions map variables to possibly empty words. The number $V$ is not part of the input to $A_V$, and no single polynomial with degree independent of $V$ is claimed. The input contains no separate length constraints, regular constraints or counting constraints: this is ordinary word-equation satisfiability.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Filling positions characterize word-equation solutions](filling-positions-characterize-solutions.md)
- [Chains in minimal solutions of quadratic equations are bounded](k-ordered-minimal-solution-steps/chain-bound-for-quadratic-equations.md)

## Expansion

Let $V_2$ be the number of variables occurring twice. Since $V_2 \le V$, the short-solution bound gives a constant $C_V$, depending only on $V$, such that every satisfiable input has a solution of length at most $C_V n$. In particular, every variable image has length at most $C_V n$.

There are at most $(C_V n + 1)^V$ tuples of nonnegative variable-image lengths in that range. For each tuple, first reject unequal induced lengths of the two sides; for equal lengths compare positions using the filling-positions criterion: join positions forced equal by the two sides and by repeated occurrences of a variable, and reject the tuple exactly when one class contains two different constants. Quadraticity and the fixed bound $V$ keep the expanded number of positions linear in the symbol count $n$, with a constant depending on $V$. Since $n \le N$, enumerating all tuples, reading and comparing their encoded symbols, and checking each tuple is polynomial in the encoded input size $N$; the exponent may depend on $V$.

The source states the fixed-$V$ conclusion as Proposition 17 without a separate printed proof. The argument above is the explicit route supplied by its preceding chain bound and its Section 3 description of filling the positions.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 2 (word equations, solutions, quadraticity and the source's standing alphabet convention), Section 3, "Positions in a Solution" and Remarks 3–5 (filling positions), Proposition 16 (the bound through twice-occurring variables), and Proposition 17 with the paragraph immediately preceding it (polynomial time for constant $V$).
