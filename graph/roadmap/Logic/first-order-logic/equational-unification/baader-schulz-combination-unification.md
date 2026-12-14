# Baader–Schulz combination of unification algorithms

Decidability of unification with linear constant restrictions in two equational theories over disjoint signatures implies decidability of unification, with free constants and function symbols, in their union.

**Theorem (Baader and Schulz, 1996).** Let $E_1$ and $E_2$ be consistent equational theories over disjoint finite signatures $\Sigma_1$ and $\Sigma_2$. A unification problem with linear constant restrictions for $E_i$ is a finite set of equations over $\Sigma_i$, free constants and variables, together with a linear order on variables and constants and the requirement that a variable may not be instantiated by a term containing a constant greater than it. If for $i = 1, 2$ solvability of $E_i$-unification problems with linear constant restrictions is decidable, then solvability of $(E_1 \cup E_2)$-unification problems over $\Sigma_1 \cup \Sigma_2$ with additional free constants is decidable; if moreover each $E_i$ has finitary unification with linear constant restrictions, so does the union, with free function symbols included.

## Expansion

The combination algorithm decomposes a mixed problem into pure subproblems by variable abstraction, then nondeterministically guesses an identification of variables, a partition of variables into those to be solved in $E_1$ and those in $E_2$ (the others being treated as constants), and a linear order representing the occurs dependencies between theories. Each pure subproblem with the induced linear constant restriction is solved independently; correctness of the guesses is ensured by combining the solutions along the order.

Key unstated prerequisites needed before this node is ready for formalization:

- Variable abstraction and purification of mixed unification problems over disjoint signatures
- Unification with linear constant restrictions and its relation to unification with free constants and disunification

## Depends on

- [Martelli–Montanari unification](../first-order-unification/unify.md)

## Proof depends on

None.

## Sources

- F. Baader and K. U. Schulz, "Unification in the union of disjoint equational theories: combining decision procedures", Journal of Symbolic Computation 21(2) (1996), 211–243, [doi:10.1006/jsco.1996.0009](https://doi.org/10.1006/jsco.1996.0009) (main theorem).
