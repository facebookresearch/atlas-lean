# Determinizability of one-counter nets is undecidable

No algorithm decides whether a one-counter net has an equivalent deterministic net, whether the initial counter is fixed at zero, every initial counter has to be matched, or some initial counter may be chosen.

**Theorem (Almagor and Yeshurun).** With one-counter nets given as inputs as in [determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md), there is no algorithm that decides, for a net $\mathcal{A}$ over an arbitrary finite alphabet, any one of the following:

1. whether $\mathcal{A}$ is $0$-determinizable;
2. whether $\mathcal{A}$ is $\forall$-determinizable;
3. whether $\mathcal{A}$ is $\exists$-determinizable.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability from a zero configuration of a lossy counter machine is undecidable](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-from-a-zero-configuration-is-undecidable.md): the undecidable problem behind items 1 and 2.
- [Finiteness of lossy reachability reduces to 0-determinizability of one-counter nets](finiteness-of-lossy-reachability-reduces-to-zero-determinizability.md): the reduction for item 1.
- [0-determinizability reduces to ∀-determinizability of one-counter nets](zero-determinizability-reduces-to-universal-determinizability.md): the reduction from item 1 to item 2.
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): the undecidable problem behind item 3.
- [Halting of two-register Minsky programs reduces to ∃-determinizability of one-counter nets](minsky-halting-reduces-to-existential-determinizability.md): the reduction for item 3.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Uniform determinizability is Ackermann-hard (Theorem 11, p. 9), and the source leaves its decidability over general alphabets open (Section 6, p. 13). Over a one-letter alphabet every one-counter net is $0$-, $\forall$- and $\exists$-determinizable, and uniform determinizability is decidable (Theorems 17 and 18, p. 13).

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0), with the numbering and page numbers of the arXiv version: Theorem 7 (p. 7) with Lemmas 3–6 (pp. 5–7), Theorem 8 with its proof (p. 7), Theorem 10 with its proof (p. 8), and for the remarks Theorem 11 (p. 9), Theorems 17 and 18 (p. 13) and Section 6 (p. 13).
