# One-variable equations have at most three or infinitely many solutions

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$, and a solution of it is a constant-preserving morphism $h$ with $h(U) = h(V)$; such a morphism is determined by the word $h(X)$, and is written $[h(X)]$, with $h(X)$ its solution word. The set of solutions of an equation $E$ is $\mathrm{Sol}(E)$, and $E$ is trivial if $U = V$.

If a one-variable word equation has only finitely many solutions, then it has at most three solutions. The empty word counts as a possible value of the variable.

The bound is attained: over $\Gamma = \{a, b\}$ the equation

$$XaXbXaabbabaXbabaabbab = abaabbabaXbabaabbXaXbX$$

has exactly the three solutions $[\varepsilon]$, $[ab]$ and $[abaabbab]$. Infinitely many solutions occur already with one occurrence of the variable on each side: $(Xab, abX)$ has the solutions $[(ab)^i]$ for $i \ge 0$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Shifting a solution set to the empty solution](shifting-a-solution-set-to-the-empty-solution.md)
- [Every nontrivial equation with two solutions has a normal form](existence-of-an-equivalent-normal-form.md)
- [Solutions of an equation in normal form are zero-sum](solutions-of-a-normal-form-equation-are-zero-sum.md)
- [The prefix sums of the two sides are permutations of each other](prefix-sums-of-the-two-sides-are-permutations.md)
- [Compressing a one-variable equation along a code](compressing-a-one-variable-equation-along-a-code.md)
- [Cutting a one-variable equation](cutting-a-one-variable-equation.md)
- [Solutions are long when the first blocks are zero-sum](solution-length-at-the-first-nonzero-sum-block.md)
- [A cut index for a periodic solution set](cut-index-for-a-periodic-solution-set.md)
- [An equation with a letter-power suffix has the empty solution](empty-solution-from-a-letter-power-suffix.md)
- [A logarithmic bound on finite solution sets, and the form of infinite ones](finite-and-infinite-solution-sets-of-one-variable-equations.md)
- [Solutions inside a periodic set](solutions-inside-a-periodic-set.md)
- [Zero-sum words form a free monoid](zero-sum-words-form-a-free-monoid.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Theorem 25, with Example 5 for the two equations; preprint arXiv:1805.09535v1.
