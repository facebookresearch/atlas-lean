# Compressing a one-variable equation along a code

Let $E$ be a one-variable word equation of the form

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n),$$

with $n \ge 1$ and constant words $u_0, \dots, u_n, v_0, \dots, v_n \in \Gamma^*$ and let $Z \subseteq \Gamma^*$ be a code with $u_i, v_i \in Z^*$ for every $i$. Then there are an alphabet $\Delta$ and an isomorphism $h : Z^* \to \Delta^*$ such that the equation

$$(h(u_0) X h(u_1) \cdots X h(u_n),\ h(v_0) X h(v_1) \cdots X h(v_n))$$

has the solution set $\{[h(x)] \mid [x] \in \mathrm{Sol}(E),\ x \in Z^*\}$. The equation $E$ may have solution words outside $Z^*$, so the compressed equation can have fewer solutions than $E$.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Codes of words](codes-of-words.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 20.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 6.1. This is the extended version of the conference paper above, and it carries the proofs.
