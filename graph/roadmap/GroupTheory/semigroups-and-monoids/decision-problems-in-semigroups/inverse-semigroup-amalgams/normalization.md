# Normalizing a reversible two-counter machine

For every deterministic reversible two-counter machine $M$ there is a normalized two-counter machine $M'$ accepting exactly the same inputs:

$$
\forall m,n\in\mathbb N,\qquad (m,n)\in\operatorname{Acc}(M')\ \Longleftrightarrow\ (m,n)\in\operatorname{Acc}(M).
$$

In particular, the initial counter values are not recoded. The target machine must alternate between counters on consecutive distinct instructions and cannot use unconditional stationary moves.

## Depends on

- [Two-counter machines and their normal form](two-counter-machines.md)

## Proof depends on

None.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §3, Proposition 1, its simulation by intermediate states, and the elimination of stationary moves following the proof, pp. 8–9.
