# Determinizability for some initial counter is undecidable

Given a one-counter net $A$ over a general finite alphabet, it is undecidable whether there exist an initial counter $c\in\mathbb N$ and a deterministic one-counter net $D$ over the same alphabet such that

$$
\mathcal L(A,c)=\mathcal L(D,0).
$$

Here $\mathcal L(A,c)$ is the language accepted from counter $c$; only the nondeterministic net's initial counter is chosen.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of halting for two-counter machines started with zero counters](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter halting reduces to determinizability at some initial counter](halting-reduction-to-some-counter.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §1, p. 18:2 (definition of $\exists$-Det); §4.2, Theorem 9, pp. 18:7–18:8.
