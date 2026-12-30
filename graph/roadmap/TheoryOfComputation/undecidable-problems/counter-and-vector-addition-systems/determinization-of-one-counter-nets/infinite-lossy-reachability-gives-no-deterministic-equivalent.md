# Infinite lossy reachability leaves the net of reversed non-runs with no deterministic equivalent from counter 0

If a lossy counter machine started at a location with all counters $0$ reaches infinitely many configurations, then no deterministic one-counter net accepts, from counter $0$, exactly the words whose reversal does not encode a run from that start.

Let $M$ be a [lossy counter machine](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) with a location $\ell_0$, and let $\Sigma$, the encoding of runs and the set $N_{M,\ell_0}\subseteq\Sigma^\ast$ of words whose reversal does not encode a run of $M$ from $\langle\ell_0,0,\dots,0\rangle$ be as on [A one-counter net accepts the reversals of the non-runs of a lossy counter machine](net-accepting-the-reversed-non-runs-of-a-lossy-counter-machine.md). Let $\mathcal A$ be the one-counter net constructed there, so that $\mathcal L(\mathcal A,0)=N_{M,\ell_0}$.

If the set $\mathrm{Post}^\ast(\langle\ell_0,0,\dots,0\rangle)$ of configurations reachable from $\langle\ell_0,0,\dots,0\rangle$ by runs of $M$ is infinite, then $\mathcal A$ is not [$0$-determinizable](determinization-notions-for-one-counter-nets.md): no deterministic one-counter net $\mathcal D$ over $\Sigma$ has $\mathcal L(\mathcal D,0)=N_{M,\ell_0}$.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [A one-counter net accepts the reversals of the non-runs of a lossy counter machine](net-accepting-the-reversed-non-runs-of-a-lossy-counter-machine.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

- [A map to a smaller finite set has a collision](../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md): a state of $\mathcal D$ repeats while it reads more letters than it has states.

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0), with the numbering and page numbers of the arXiv version: Lemma 6 with its proof (Section 4.1, p. 7).
