# The prefix sums of the two sides are permutations of each other

Consider a nontrivial a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$, and put $s_i = \Sigma(u_0 \cdots u_{i-1})$ and $t_i = \Sigma(v_0 \cdots v_{i-1})$ for $i \in \{1, \dots, n\}$. If the equation has at least two zero-sum solutions, then $(s_1, \dots, s_n)$ is a permutation of $(t_1, \dots, t_n)$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)
- [An equation with two solutions has equally many occurrences on each side](occurrences-of-the-variable-in-a-one-variable-equation.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 17, whose proof is omitted in this conference version; preprint arXiv:1805.09535v1.
