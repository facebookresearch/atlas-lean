# Satisfiability of k-ordered quadratic word equations is in NP

For every fixed $k \ge 1$, deciding whether a given $k$-ordered quadratic word equation has a solution belongs to NP.

The instance consists of a terminal alphabet and a [$k$-ordered quadratic word equation](k-ordered-quadratic-word-equations.md) $\alpha=\beta$ written explicitly over variables and that alphabet. The parameter $k$ is fixed outside the input. There are no auxiliary length constraints or regular constraints. A solution maps variables to possibly empty words over the terminal alphabet, fixes the terminal symbols, and makes the two sides equal.

## Depends on

- [$k$-ordered quadratic word equations](k-ordered-quadratic-word-equations.md)
- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Minimal solutions of k-ordered quadratic word equations are linearly bounded](k-ordered-quadratic-minimal-solutions-are-linearly-bounded.md)

## Expansion

If an instance of length $n=|\alpha\beta|$ is satisfiable, a minimal solution has length at most $C_k n$ for a constant $C_k$ depending only on the fixed $k$. Every variable occurring in the equation therefore has an image of length at most $C_k n$, and there are at most $n$ variables. A polynomial-size certificate lists those images. The verifier substitutes them into the two explicitly written sides and compares the resulting words in polynomial time.

The source states this NP upper bound directly in Proposition 19. It makes no uniform claim in which $k$ is another part of the input.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "Upper Bounds on the Length of Minimal Solutions to Certain Quadratic Word Equations", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), LIPIcs 138, Article 44, pp. 44:1–44:15, 2019, <https://doi.org/10.4230/LIPIcs.MFCS.2019.44>, Section 2 (the satisfiability problem, solution length, and polynomial-time checking of an explicit substitution), Theorem 1 (the source's general short-solution criterion for NP), and Proposition 19 (the bound for fixed $k$ and the resulting membership in NP).
