# Proof obligation: correctness of the reduction to zero-determinizability

Lemma 5 concerns the particular net in the construction of Lemma 4, not an arbitrary one-counter net. Its input is a lossy counter machine $M$ and an initial location $\ell_0$, with every counter initially zero.

## Expansion

The two directions to justify for the constructed net $A$ are that finite reachability from $\langle\ell_0,(0,\ldots,0)\rangle$ gives a deterministic net with language $\mathcal L(A,0)$ from zero, and that infinite reachability rules out every such deterministic net. This comparison requires a construction with the specified language of invalid reversed runs.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

- [Recognition of invalid reversed runs](net-for-invalid-reversed-runs.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.1, Lemmas 4–5, pp. 18:5–18:6; Appendix A.4, pp. 18:21–18:22.
