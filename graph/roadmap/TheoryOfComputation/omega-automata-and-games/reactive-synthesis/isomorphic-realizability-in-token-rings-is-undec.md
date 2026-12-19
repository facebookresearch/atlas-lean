# Isomorphic realizability in token rings is undecidable

No algorithm decides whether an LTL specification without the next-time operator is realized in a token ring by copies of a
single process implementation, already for rings with two processes.

**Theorem.** For every fixed number $k \ge 2$ of system processes, the
[isomorphic realizability problem](token-rings-and-isomorphic-and-parameterized-rea.md) is undecidable for token rings with $k$
processes and specifications in LTL$\setminus$X: given such a token ring and a specification $\varphi$, it is undecidable
whether a single implementation $\mathcal{T}$ exists such that the ring with $\mathcal{T}$ at every process satisfies
$\varphi$.

When the simulated machine halts, the specification of the reduction is realized by a finite implementation, and otherwise it
is not realizable at all, so the problem remains undecidable when the implementation is required to be finite. Distributed realizability was known to be undecidable for
two synchronous processes with incomparable information (Pnueli and Rosner); here the processes are identical, asynchronous,
and can communicate only through the token.

## Depends on

- [Token rings and isomorphic and parameterized realizability](token-rings-and-isomorphic-and-parameterized-rea.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Two-process consistency forces the machine run](../imperfect-information-and-multiplayer-games/two-process-consistency-forces-the-machine-run.md)

## Expansion

The [two-process consistency lemma](../imperfect-information-and-multiplayer-games/two-process-consistency-forces-the-machine-run.md) isolates the synchronous part of the reduction: the specification compares the outputs at simultaneous starts, requiring equality when the start counts agree and a legal machine step when one process is one start ahead. Because neither process sees the other's inputs or outputs, these tests force each requested block to match the corresponding configuration. To require eventual output of a halt, the reduction must separately arrange progress, for example by conditioning that obligation on infinitely many starts. Jacobs and Bloem then use one fair token cycle per synchronous step and replace next-time tests by tests at the next receipt of the token by process $1$. The token-cycle simulation, the translation into LTL without next time, and the argument that the same implementation serves every process remain to be expanded (Jacobs and Bloem, §3.3, proof of Theorem 3.4, pp. 8–9).

## Sources

- S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; Theorem 3.4 of the version arXiv:1401.3588v2 with its proof.
