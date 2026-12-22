# Strongly transcendental elements

Let $R$ and $S$ be commutative rings with identity, with an $R$-algebra structure on $S$ given by $\iota:R\to S$. An element $x\in S$ is **strongly transcendental over $R$ in $S$** if, for every $u\in S$ and every polynomial $p(T)=\sum_i a_iT^i$ over $R$, one has

$$u\sum_i\iota(a_i)x^i=0\quad\Longrightarrow\quad u\,\iota(a_i)=0\quad\text{for every }i.$$

The coefficient equations take place in $S$. Neither injectivity of $\iota$ nor cancellation of $u$ is assumed.

## Idea

A multiplier can annihilate a polynomial value without being zero. The strong condition forces it to annihilate each coefficient separately, explaining both the field comparison and the localization tests.

## Statements

- [The coefficient test for a strongly transcendental element](coefficient-annihilators.md)
- [Strong and ordinary transcendence in a field](field-comparison.md) — explains when cancellation recovers the usual polynomial test.
- [A fraction-field test for strong transcendence](fraction-field-test.md) — relates the test over a domain to transcendence over its fraction field.
- [Strong transcendence descends through an algebra embedding](injective-descent.md) — transports the coefficient test back through an injective map.
- [Localizing the ambient algebra preserves strong transcendence](localizing-the-algebra.md) — tests stability when denominators are inverted upstairs.
- [Strong transcendence after localizing the coefficient ring](localizing-the-base.md) — tracks the effect of inverting coefficients downstairs.
- [Strong transcendence modulo a minimal prime](minimal-prime-quotients.md) — relates coefficient annihilation to ordinary transcendence on components.

## Sources

- M. E. Alonso, T. Coquand and H. Lombardi, [*Revisiting Zariski Main Theorem from a constructive point of view*](https://arxiv.org/pdf/1602.00597v1), *Journal of Algebra* **406** (2014), 46–68; locators in the corrected arXiv:1602.00597v1 (2016): §2.2, pp. 6–7, definition and Lemma 2.9.
- The Stacks Project, *Algebra*, §10.123, [Definition 10.123.7, Tag 00PZ](https://stacks.math.columbia.edu/tag/00PZ), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, and [Lemma 10.123.8, Tag 00Q0](https://stacks.math.columbia.edu/tag/00Q0).
