# Finite lossy reachability makes the net of reversed non-runs 0-determinizable

If a lossy counter machine started at a location with all counters $0$ reaches only finitely many configurations, then the one-counter net that accepts the reversals of its non-runs has an equivalent deterministic net from counter $0$.

Let $M$ be a [lossy counter machine](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) with a location $\ell_0$, and let $\Sigma$, the encoding of runs and the set $N_{M,\ell_0}\subseteq\Sigma^\ast$ of words whose reversal does not encode a run of $M$ from $\langle\ell_0,0,\dots,0\rangle$ be as on [A one-counter net accepts the reversals of the non-runs of a lossy counter machine](net-accepting-the-reversed-non-runs-of-a-lossy-counter-machine.md). Let $\mathcal A$ be the one-counter net constructed there, so that $\mathcal L(\mathcal A,0)=N_{M,\ell_0}$.

If the set $\mathrm{Post}^\ast(\langle\ell_0,0,\dots,0\rangle)$ of configurations reachable from $\langle\ell_0,0,\dots,0\rangle$ by runs of $M$ is finite, then $N_{M,\ell_0}$ is a [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md), and $\mathcal A$ is [$0$-determinizable](determinization-notions-for-one-counter-nets.md): a deterministic finite automaton for $N_{M,\ell_0}$, read as a deterministic one-counter net all of whose transitions have effect $0$, accepts $N_{M,\ell_0}$ from counter $0$.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [A one-counter net accepts the reversals of the non-runs of a lossy counter machine](net-accepting-the-reversed-non-runs-of-a-lossy-counter-machine.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

- [Complements of regular languages are regular](../../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/complements-of-regular-languages-are-regular.md)

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0), with the numbering and page numbers of the arXiv version: Lemma 5 with its proof (Section 4.1, p. 6) and the construction of its deterministic automaton (Appendix A.4, p. 18).
