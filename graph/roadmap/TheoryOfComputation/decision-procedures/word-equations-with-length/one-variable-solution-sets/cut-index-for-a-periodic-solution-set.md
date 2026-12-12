# A cut index for a periodic solution set

Consider a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$, with solution set $[p^*]$ for a primitive word $p$, and let $u_0 = v_n = \varepsilon$. Let $j \in \{0, \dots, n\}$ be the largest index such that the lengths of $u_0, \dots, u_{j-1}$ and of $v_0, \dots, v_{j-1}$ are all divisible by $|p|$. Then $j > 0$ and

$$|v_0 \cdots v_{j-1}| - |u_0 \cdots u_j| \le |p|.$$

Here $[p^*] = \{[p^i] \mid i \ge 0\}$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [An equation with two solutions has equally many occurrences on each side](occurrences-of-the-variable-in-a-one-variable-equation.md)

## Proof depends on

- [Nontrivial rotations move a primitive word](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/rotate-ne-of-is-primitive-word.md)

## Remarks

The source's claims beyond the statement above. "Then $j > 0$ and $|v_0 \cdots v_{j-1}| - |u_0 \cdots u_j| < |p|$." (extended version, Lemma 6.4). This page keeps the conference version's $\le$, which the strict inequality implies.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 23.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 6.4. This is the extended version of the conference paper above, and it carries the proofs.
