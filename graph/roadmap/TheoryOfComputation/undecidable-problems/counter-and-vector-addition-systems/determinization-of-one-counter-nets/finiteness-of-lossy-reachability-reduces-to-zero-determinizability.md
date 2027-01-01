# Finiteness of lossy reachability reduces to 0-determinizability of one-counter nets

From a lossy counter machine and one of its locations one can compute a one-counter net that has an equivalent deterministic net from counter $0$ exactly when the machine, started there with all counters $0$, reaches only finitely many configurations.

**Lemma (Almagor and Yeshurun).** Under standard effective encodings of lossy counter machines with a location and of one-counter nets, there is a computable map sending a [lossy counter machine](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) $M$ with counters $c_1, \dots, c_n$ and a location $\ell_0$ to a [one-counter net](determinization-notions-for-one-counter-nets.md) $\mathcal{A}$ that is $0$-determinizable if and only if the set $\mathrm{Post}^\ast(\langle \ell_0, 0, \dots, 0 \rangle)$ of configurations reachable from $\langle \ell_0, 0, \dots, 0 \rangle$ by runs of $M$ is finite. So finiteness of reachability from a zero configuration is [many-one reducible](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $0$-determinizability.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A one-counter net accepts the reversals of the non-runs of a lossy counter machine](net-accepting-the-reversed-non-runs-of-a-lossy-counter-machine.md)
- [Finite lossy reachability makes the net of reversed non-runs 0-determinizable](finite-lossy-reachability-gives-a-zero-determinizable-net.md)
- [Infinite lossy reachability leaves the net of reversed non-runs with no deterministic equivalent from counter 0](infinite-lossy-reachability-gives-no-deterministic-equivalent.md)

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0): lossy counter machines (Section 4, p. 5, where a zero test also asks the counter to be zero before the step), Lemmas 4, 5 and 6 with their proofs (Section 4.1, pp. 5–7), and Appendices A.3 (pp. 16–18), whose gadget for a zero test checks the counter only after the step (Figure 6(b), p. 16), and A.4 (p. 18), with the numbering and page numbers of the arXiv version.
