# Finiteness of lossy reachability reduces to 0-determinizability of one-counter nets

From a lossy counter machine and one of its locations one can compute a one-counter net that has an equivalent deterministic net from counter $0$ exactly when the machine, started there with all counters $0$, reaches only finitely many configurations.

**Lemma (Almagor and Yeshurun).** Under standard effective encodings of lossy counter machines with a location and of one-counter nets, there is a computable map sending a [lossy counter machine](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md) $M$ with counters $c_1, \dots, c_n$ and a location $\ell_0$ to a [one-counter net](determinization-notions-for-one-counter-nets.md) $\mathcal{A}$ that is $0$-determinizable if and only if the set $\mathrm{Post}^\ast(\langle \ell_0, 0, \dots, 0 \rangle)$ of configurations reachable from $\langle \ell_0, 0, \dots, 0 \rangle$ by runs of $M$ is finite. So finiteness of reachability from a zero configuration is [many-one reducible](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to $0$-determinizability.

## Depends on

- [Lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion adds a page for each of the following, with the source's encoding of a configuration $\langle \ell, a_1, \dots, a_n \rangle$ as the word $\ell\, z_1^{a_1} \cdots z_n^{a_n}$ and of a run as the concatenation of its configurations.

- A one-counter net, computed from $M$ and $\ell_0$, whose language from counter $0$ consists of the words whose reversal does not encode a run of $M$ from $\langle \ell_0, 0, \dots, 0 \rangle$ (Lemma 4, p. 6; Appendix A.3, pp. 16–18).
- If $\mathrm{Post}^\ast(\langle \ell_0, 0, \dots, 0 \rangle)$ is finite, that language is regular, and a deterministic finite automaton for it, read as a deterministic one-counter net whose transitions have effect $0$, matches the net from counter $0$ (Lemma 5, p. 6; Appendix A.4, p. 18).
- If it is infinite, no deterministic one-counter net matches the net from counter $0$ (Lemma 6, p. 7).

The source's zero test (p. 5) also asks the tested counter to be $0$ before the step, unlike the lossy steps of the linked page. The expansion pages use the lossy steps of the linked page.

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0): lossy counter machines (Section 4, p. 5, where a zero test also asks the counter to be zero before the step), Lemmas 4, 5 and 6 with their proofs (Section 4.1, pp. 5–7), and Appendices A.3 (pp. 16–18), whose gadget for a zero test checks the counter only after the step (Figure 6(b), p. 16), and A.4 (p. 18), with the numbering and page numbers of the arXiv version.
