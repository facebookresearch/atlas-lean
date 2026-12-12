# An equation with two solutions has equally many occurrences on each side

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair $(U, V)$ of words over $\Gamma \cup \{X\}$, and a solution of it is a constant-preserving morphism $h$ with $h(U) = h(V)$; such a morphism is determined by the word $h(X)$, and is written $[h(X)]$, with $h(X)$ its solution word. The set of solutions of an equation $E$ is $\mathrm{Sol}(E)$, and $E$ is trivial if $U = V$.

If the two sides of a one-variable word equation contain different numbers of occurrences of the variable, then the equation has at most one solution; a length argument gives this. Hence a nontrivial one-variable equation with more than one solution has the same number $n \ge 1$ of occurrences of $X$ on each side, and so can be written as

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n)$$

with constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$, and then $|u_0 \cdots u_n| = |v_0 \cdots v_n|$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 4 (the first paragraph, and equation (1)).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Section 4. This is the extended version of the conference paper above, and it carries the proofs.
