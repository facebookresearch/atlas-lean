# One-variable equations have at most three or infinitely many solutions

A word equation in one variable with constants has either infinitely many solutions or at most three, and three is attained. The empty word counts as a possible value of the variable.

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$; a solution is a constant-preserving morphism $h : (\Gamma \cup \{X\})^* \to \Gamma^*$ with $h(U) = h(V)$. It is determined by the word $h(X)$, which may be empty. If such an equation has only finitely many solutions, then it has at most three solutions.

The bound is attained: over $\Gamma = \{a, b\}$ the equation

$$XaXbXaabbabaXbabaabbab \;=\; abaabbabaXbabaabbXaXbX$$

has exactly the three solutions $h(X) \in \{\varepsilon,\ ab,\ abaabbab\}$. An equation with infinitely many solutions exists already with one occurrence of $X$ on each side: $Xab = abX$ has the solutions $h(X) = (ab)^i$, $i \ge 0$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [A finite solution set shifts to one containing the empty word](one-variable-shift-to-empty-solution.md)
- [Normal form of a one-variable word equation](one-variable-normal-form.md)
- [Prefix sums and heights of a normal-form equation](normal-form-prefix-sums-and-heights.md)
- [Zero-sum words and the free monoid they form](zero-sum-words.md)

## Proof outline

The argument bounds a shortest counterexample. By the shift above it is enough to treat equations that have the empty solution, and by the reduction to [normal form](one-variable-normal-form.md) such an equation may be assumed to satisfy (N1)–(N3) after renaming the alphabet, without growing. All of its solutions are then zero-sum, so the [prefix-sum and height constraints](normal-form-prefix-sums-and-heights.md) apply to an equation with at least three nonempty solutions.

A shortest such counterexample is then shortened, which is the contradiction. When all the constant factors are zero-sum, the freeness of the zero-sum submonoid gives a code compression to a shorter equation with the same solutions. Otherwise the equation is cut at the first index whose factor is not zero-sum, keeping all nonempty solutions; a length-preserving morphism, a second cut and a compression then give a shorter equation that still has the empty solution and at least three but finitely many nonempty solutions. That the cut equations keep only finitely many solutions uses earlier results on one-variable equations that the source cites. The lemmas carrying out the shortening are internal to the source and have no pages of their own.

## Remarks

The example above was checked by the source and, by brute force over $\{a, b\}$, has no further solution of length at most $12$.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 25 (the bound), Example 5 (the equations above and their solution sets), Section 6 with Lemmas 20–24 (the shortening argument) and Section 7 (proof of Theorem 25, which also uses Theorem 6 and Lemma 7, cited there from earlier work); preprint arXiv:1805.09535v1.
