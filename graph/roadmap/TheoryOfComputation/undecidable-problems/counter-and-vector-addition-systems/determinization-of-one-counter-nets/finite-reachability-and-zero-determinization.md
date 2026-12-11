# Finite reachability characterizes zero-determinizability of the reversed-run net

Let $M$ be a lossy counter machine and $\ell_0$ one of its locations. Let $A$ be the net constructed to accept, from counter zero, the complement of the reversed encodings of runs from $\langle\ell_0,(0,\ldots,0)\rangle$. The reachability set of that configuration is finite if and only if $A$ is $0$-determinizable: there is a deterministic one-counter net $D$ such that $\mathcal L(A,0)=\mathcal L(D,0)$.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [A one-counter net recognizes invalid reversed runs](net-for-invalid-reversed-runs.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.1, Lemma 5, p. 18:6; Appendix A.4, pp. 18:21–18:22 (finite-state construction and the unbounded-counter argument).
