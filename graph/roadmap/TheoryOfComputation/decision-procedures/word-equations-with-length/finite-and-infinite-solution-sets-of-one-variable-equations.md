# A logarithmic bound on finite solution sets, and the form of infinite ones

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$, and a solution of it is a constant-preserving morphism $h$ with $h(U) = h(V)$; such a morphism is determined by the word $h(X)$, and is written $[h(X)]$, with $h(X)$ its solution word. The set of solutions of an equation $E$ is $\mathrm{Sol}(E)$, and $E$ is trivial if $U = V$.

Let $E$ be a one-variable word equation and let $n$ be the number of occurrences of the variable in it.

1. There is a constant $c$ such that, if $\mathrm{Sol}(E)$ is finite, then it has at most $8 \log n + c$ elements.
2. If $\mathrm{Sol}(E)$ is infinite and $E$ is not trivial, then there are words $p, q$ such that $pq$ is primitive and $\mathrm{Sol}(E) = [(pq)^* p]$, that is, the solution words are exactly the words $(pq)^i p$ with $i \ge 0$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 6, which cites Laine and Plandowski, Theorems 23, 26 and 29; preprint arXiv:1805.09535v1.
- Markku Laine and Wojciech Plandowski, "Word equations with one unknown", *International Journal of Foundations of Computer Science* 22(2):345–375, 2011, <https://doi.org/10.1142/S0129054111008088>, Theorems 23, 26 and 29, as the source cites them.
