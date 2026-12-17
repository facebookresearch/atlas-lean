# Cutting a one-variable equation

Consider a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$. Let $k \in \{1, \dots, n\}$ and let

$$d = |v_0 \cdots v_{k-1}| - |u_0 \cdots u_k| \ge 0.$$

If every nonempty solution word has length at least $d$, and $y$ is the common prefix of length $d$ of all nonempty solution words, then every nonempty solution of the equation is a solution of

$$(u_0 X u_1 \cdots X u_k y,\ v_0 X v_1 \cdots v_{k-1} X).$$

The cut equation can have further solutions, and need not have the empty solution. The source allows $k = 0$ as well: the right-hand side is then the empty word, and $d \ge 0$ forces $u_0 = y = \varepsilon$, so the cut equation is the trivial $(\varepsilon, \varepsilon)$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [An equation with two solutions has equally many occurrences on each side](occurrences-of-the-variable-in-a-one-variable-equation.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 21.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 6.2. This is the extended version of the conference paper above, and it carries the proofs.
