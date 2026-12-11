# Zero-determinizability of one-counter nets is undecidable

Given a one-counter net $A$ over a general finite alphabet, it is undecidable whether there is a deterministic one-counter net $D$ over that alphabet such that

$$
\mathcal L(A,0)=\mathcal L(D,0).
$$

Here $\mathcal L(A,c)$ is the language accepted by $A$ from initial counter $c$.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of lossy reachability from zero is undecidable](zero-start-finiteness-is-undecidable.md)
- [A one-counter net recognizes invalid reversed runs](net-for-invalid-reversed-runs.md)
- [Finite reachability characterizes zero-determinizability of the reversed-run net](finite-reachability-and-zero-determinization.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §1, p. 18:2 (definition of $0$-Det); §4.1, Theorem 6, p. 18:6.
