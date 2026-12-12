# Shifting a solution set to the empty solution

Let $E$ be a one-variable word equation whose solution set is finite, $\mathrm{Sol}(E) = \{[x_0], \dots, [x_m]\}$, with $|x_0| \le |x_i|$ for all $i$. There is a one-variable word equation $E'$ with

$$\mathrm{Sol}(E') = \{[\varepsilon],\ [x_0^{-1} x_1],\ \dots,\ [x_0^{-1} x_m]\},$$

where $x_0^{-1} x_i$ is the word $x_i$ with its prefix $x_0$ removed. In particular $E'$ has as many solutions as $E$, one of them the empty solution.

## Depends on

- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [A shorter solution word is a prefix and a suffix of a longer one](shorter-solutions-are-prefixes-and-suffixes.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 13.
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Lemma 4.1. This is the extended version of the conference paper above, and it carries the proofs.
