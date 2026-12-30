# A one-variable solution bound implies the 17-equation independent-system bound

If every one-variable word equation with constants has either infinitely many solutions or at most three, then every independent system of constant-free word equations in three unknowns that has a nonperiodic solution has at most 17 equations.

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation with constants is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$. A *solution word* is a word $w \in \Gamma^*$ such that the constant-preserving morphism $[w] : (\Gamma \cup \{X\})^* \to \Gamma^*$ that fixes $\Gamma$ and sends $X$ to $w$ satisfies $[w](U) = [w](V)$; the empty word $\varepsilon$ is allowed.

Assume that, over every alphabet of constants, every word equation in one variable has infinitely many solution words or at most three solution words. Let $\Xi = \{x, y, z\}$ and let $\Sigma$ be an alphabet. Then every [independent system](independent-systems-of-word-equations.md) of constant-free word equations over $\Xi$ with a nonperiodic solution $h : \Xi^* \to \Sigma^*$ has at most $17$ equations.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Quadratic, regular and regular-ordered word equations](../../word-equations-with-length/restricted-classes-of-word-equations.md), for one-variable equations with constants.
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [From a one-variable solution bound to decreasing chains of one-variable equations](one-variable-bound-gives-decreasing-chains.md)
- [The three-generator classification for three-variable constant-free equations](three-generator-classification.md)
- [Certificate-counting lemmas for nonperiodic solutions of three-variable equations](certificate-counting-for-nonperiodic-solutions.md)
- [The final count for the 17-equation independent-system bound](final-count-for-the-17-equation-bound.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", ICALP 2018, LIPIcs 107, Article 136 (2018), <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 8, which states this implication as the relevant special case of the second source; Section 8 for the three-generator-subsemigroup basis.
- Dirk Nowotka and Aleksi Saarela, "One-Variable Word Equations and Three-Variable Constant-Free Word Equations", International Journal of Foundations of Computer Science 29(5) (2018), 935–950, <https://doi.org/10.1142/S0129054118420121>, Lemma 12, Theorems 14 and 17, Lemmas 19–26, and Theorem 28; the page states the three-solution special case identified explicitly by the first source's Theorem 8.
