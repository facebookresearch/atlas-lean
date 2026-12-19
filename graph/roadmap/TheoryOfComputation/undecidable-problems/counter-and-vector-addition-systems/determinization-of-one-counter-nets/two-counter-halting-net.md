# The one-counter net for two-counter halting

Given a two-counter Minsky machine $M$ started with both counters at zero, one can construct a one-counter net $B$ whose alphabet $\Gamma$ consists of the machine's descriptive command letters and a distinct separator $\#$. Its behavior has two cases:

- If $M$ halts, there exists $c\in\mathbb N$ such that $\mathcal L(B,c)=\Gamma^*$. Here universality is over the full input alphabet of the constructed net, including the separator.
- If $M$ does not halt, for every $c\in\mathbb N$ there is a word $w_c\in\Gamma^*$ such that no run of $B$ from counter $c$ on $w_c$ can continue to an accepting state on any word in $\{\#\}^*$.

## Depends on

- [Two-counter machines started with zero counters](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [One-counter nets and their languages](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor, Udi Boker, Piotr Hofman and Patrick Totzke, [*Parametrized Universality Problems for One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2020.47), CONCUR 2020, §2, p. 47:4 (initial counters); §3.1, pp. 47:5–47:7, Figure 1 and proof of Theorem 1 (construction, alphabet including the separator, and the halting case).
- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.2, Theorem 8, second bullet, p. 18:7 (the nonhalting suffix condition); proof of Theorem 9, pp. 18:7–18:8 (use of both cases).
