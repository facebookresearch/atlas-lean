# A finite solution set shifts to one containing the empty word

Let $\Gamma$ be an alphabet of constants, $X$ a variable, and $(U, V)$ a one-variable word equation, that is, a pair of words over $\Gamma \cup \{X\}$. A solution is a constant-preserving morphism $h$ with $h(U) = h(V)$, determined by the word $h(X)$, which may be empty.

Suppose the equation has finitely many solutions and at least one, and let $x_0$ be a shortest solution word. Then $x_0$ is a prefix of every solution word, and substituting $x_0 X$ for $X$ gives a one-variable equation whose solution words are exactly the words $x_0^{-1} x$ for the solution words $x$ of the original equation. In particular the new equation has the same number of solutions and the empty word is one of them.

So a bound on the number of solutions of equations that have the empty solution gives the same bound for all equations with finitely many solutions.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 4, Lemma 13; preprint arXiv:1805.09535v1.
