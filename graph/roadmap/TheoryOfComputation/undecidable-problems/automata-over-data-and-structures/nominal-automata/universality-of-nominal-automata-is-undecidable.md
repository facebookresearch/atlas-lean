# Universality of non-guessing nominal automata is undecidable

There is no algorithm that decides, given a finite representation of a nondeterministic, non-guessing [nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal A$ over the equality atoms with a nonempty input alphabet $\Sigma$, whether $\mathcal L(\mathcal A)=\Sigma^*$.

This holds already for alphabets of the form $\Sigma_0\times\mathbb A$ with $\Sigma_0$ finite and for automata in which every state is supported by at most two atoms.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): halting from zero counters is undecidable
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md): the instruction format

## Expansion

Find the locator of this result in the work of Bojańczyk to which the cited paper credits it. The proof codes the runs of a two-counter machine by data words and accepts the words that are not such codes.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; in the numbering of arXiv:1910.11666v7, Proposition 5.3 and its proof (not read; unverified), which uses the undecidability of universality and credits it to Bojańczyk.
- The proof given with this page is derived here.
