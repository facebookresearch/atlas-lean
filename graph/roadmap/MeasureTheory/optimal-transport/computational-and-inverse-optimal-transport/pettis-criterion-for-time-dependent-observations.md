# Pettis criterion for time-dependent observations

Under the hypotheses on $V,H_t,i_t$ in the time-dependent observation spaces, a section $f(t)\in H_t$ is strongly measurable if and only if both conditions hold:

- For each $a\in V$, the function $t\mapsto\langle i_t a,f(t)\rangle_{H_t}$ is Lebesgue measurable.
- There is a single countable set $S\subset V$ such that $f(t)\in\overline{i_t(S)}$ in the norm of $H_t$ for almost every $t$.

## Depends on

- [Time-dependent observation spaces](dynamic-transport-minimizers/time-dependent-observation-spaces.md)

## Proof depends on

None.

## Expansion

For the reverse implication, enumerate the countable set, prove measurability of the approximation errors, then truncate the measurable choices to finite-valued functions with summable exceptional measures.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), (H1)–(H3), p. 2359; Definitions 3.1–3.2 and Theorem 3.5, p. 2360; proof in Appendix B, pp. 2377–2378.
