# Proof obligation: undecidability of zero-determinizability

The input to $0$-Det is a one-counter net $A$ over a general finite alphabet. The question is whether there is a deterministic one-counter net $D$ over the same alphabet such that

$$
\mathcal L(A,0)=\mathcal L(D,0).
$$

Both languages are taken from counter zero.

## Expansion

The undecidability argument in Theorem 6 starts from finiteness of lossy reachability from zero. It needs that starting problem under the specified step convention, an effective recognizer of invalid reversed runs, and the correctness of the reduction for the resulting net.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness from zero under the guarded zero-test convention](zero-start-finiteness-is-undecidable.md)
- [Recognition of invalid reversed runs](net-for-invalid-reversed-runs.md)
- [Correctness of the reduction to zero-determinizability](finite-reachability-and-zero-determinization.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §1, p. 18:2 (definition of $0$-Det); §4.1, Lemmas 4–5 and Theorem 6, pp. 18:5–18:6.
