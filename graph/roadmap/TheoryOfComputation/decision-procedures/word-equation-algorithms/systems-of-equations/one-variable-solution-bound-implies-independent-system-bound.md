# A one-variable solution bound implies the 17-equation independent-system bound

If every one-variable word equation with constants has either infinitely many solutions or at most three, then every independent system of constant-free word equations in three unknowns that has a nonperiodic solution has at most 17 equations.

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation with constants is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$. A *solution word* is a word $w \in \Gamma^*$ such that the constant-preserving morphism $[w] : (\Gamma \cup \{X\})^* \to \Gamma^*$ that fixes $\Gamma$ and sends $X$ to $w$ satisfies $[w](U) = [w](V)$; the empty word $\varepsilon$ is allowed.

Assume that, over every alphabet of constants, every word equation in one variable has infinitely many solution words or at most three solution words. Let $\Xi = \{x, y, z\}$ and let $\Sigma$ be an alphabet. Then every [independent system](independent-systems-of-word-equations.md) of constant-free word equations over $\Xi$ with a nonperiodic solution $h : \Xi^* \to \Sigma^*$ has at most $17$ equations.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)
- [Quadratic, regular and regular-ordered word equations](../../word-equations-with-length/restricted-classes-of-word-equations.md), for one-variable equations with constants.
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Expansion

This page is still a high-level node for the proof of the connection. A good expansion should split the reduction from a finite bound on one-variable solution sets to strictly independent one-variable systems (Lemma 12 and Theorem 13 of the second source), the classification and certificate-counting lemmas for nonperiodic solutions of three-variable equations (in particular Lemmas 17, 20, 23 and 25), and the final counting argument (Theorem 26).

That connection rests on the description of three-generator subsemigroups of a free semigroup by L. G. Budkina and Al. A. Markov, or on the similar result of J.-C. Spehner cited by the sources. A breakdown should add source-backed pages for that characterization and for the intermediate solution classes before this implication becomes ready to formalize.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", ICALP 2018, LIPIcs 107, Article 136 (2018), <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 8, which states this implication as the relevant special case of the second source; Section 8 for the three-generator-subsemigroup basis.
- Dirk Nowotka and Aleksi Saarela, "One-Variable Word Equations and Three-Variable Constant-Free Word Equations", International Journal of Foundations of Computer Science 29(5) (2018), 935–950, <https://doi.org/10.1142/S0129054118420121>, Theorem 13, Lemmas 17, 20, 23 and 25, and Theorem 26; the page states the three-solution special case identified explicitly by the first source's Theorem 8.
