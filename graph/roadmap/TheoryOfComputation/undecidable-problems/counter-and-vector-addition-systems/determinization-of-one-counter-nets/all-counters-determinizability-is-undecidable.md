# Proof obligation: undecidability of all-counter determinizability

For a one-counter net $A$ over a general finite alphabet, $\forall$-Det asks whether for every initial counter $c\in\mathbb N$ there is a deterministic one-counter net $D$ over the same alphabet such that

$$
\mathcal L(A,c)=\mathcal L(D,0).
$$

The deterministic net may depend on $c$ and starts from zero.

## Expansion

Theorem 7 uses the fresh-initial-letter reduction from $0$-Det to $\forall$-Det. That reduction compares the two decision problems; concluding undecidability by this route also requires undecidability of $0$-Det.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability proof obligation for zero-determinizability](zero-determinizability-is-undecidable.md)
- [A fresh initial letter reduces zero-determinizability to all-counter determinizability](prefix-reduction-to-all-counters.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §1, p. 18:2 (definition of $\forall$-Det); §4.2, Theorem 7 and Figure 2, p. 18:7.
