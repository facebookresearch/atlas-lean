# Normal form of a one-variable equation

Consider a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$. It is in *normal form* if

- (N1) it has the empty solution and at least one other zero-sum solution;
- (N2) $|u_0 \cdots u_i| < |v_0 \cdots v_i|$ for all $i \in \{0, \dots, n-1\}$;
- (N3) $|u_0 \cdots u_i| \le |v_0 \cdots v_{i-1}|$ for all $i \in \{0, \dots, n\}$.

In (N3) the word $v_0 \cdots v_{i-1}$ is empty for $i = 0$. These conditions force $u_0 = v_n = \varepsilon$: (N3) at $i = 0$ gives $|u_0| \le 0$, and (N3) at $i = n$ together with $|u_0 \cdots u_n| = |v_0 \cdots v_n|$ gives $|v_n| \le 0$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)
- [An equation with two solutions has equally many occurrences on each side](occurrences-of-the-variable-in-a-one-variable-equation.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 4 (equation (1) and conditions (N1)–(N3)).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Section 4. This is the extended version of the conference paper above, and it carries the proofs.
