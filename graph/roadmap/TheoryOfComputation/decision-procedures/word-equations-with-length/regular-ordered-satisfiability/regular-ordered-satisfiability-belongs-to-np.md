# Regular-ordered word equation satisfiability belongs to NP

A satisfiable regular-ordered word equation has a polynomial-size certificate: an explicit substitution from a shortest solution.

Let $\alpha=\beta$ be a regular-ordered equation with nonempty sides and length $n=|\alpha\beta|$ counted in symbols. The finite alphabet of constants is given with the input. Solutions fix the constants and can map variables to the empty word. Deciding satisfiability is in NP; variables occurring on only one side are allowed.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Minimal solutions of regular-ordered equations are short](../minimal-solutions-of-regular-ordered-equations/regular-ordered-minimal-solutions-are-short.md)

## Proof outline

If the equation has a solution, choose $h$ minimizing $|h(\alpha)|$. The per-variable bound is **strict**: $|h(x)|<n$ for every variable occurring in the input. There are at most $n$ such variables. A certificate gives their images in order of first occurrence, using length fields and indices into the explicit alphabet. It uses at most $n(n-1)$ letter symbols and polynomially many bits. Each substituted side also has at most $n(n-1)$ symbols. A verifier checks the equation's syntactic restrictions and the certificate's lengths and alphabet indices, substitutes on both sides, and compares them. This runs in polynomial time in the bit length of the input and certificate; an accepted certificate is itself a solution.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 2 (equations and substitutions), Proposition 17 and Theorem 18, p. 18:11.
