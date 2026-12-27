# Regularity of the reachable configurations is undecidable

Given a well-founded reversible Turing machine $T$, it is undecidable whether
$\mathrm{Reach}_T$ is a regular language. The input is the machine, not an automaton for
$\mathrm{Reach}_T$. The language consists of the configuration words along the run from the
blank tape, including its initial word.

## Depends on

- [Reversible Turing machines and their configuration graphs](reversible-machine-configurations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of deterministic reversible Turing machines is undecidable](reversible-machine-halting.md)
- [Finite languages are regular](../../finite-languages/of-finite.md)
- [Homomorphic images of regular languages over finite alphabets are regular](../../closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)
- [The pumping criterion for non-regularity](../../the-pumping-lemma-for-regular-languages/not-is-regular-of-pumping.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The reduction in Lemma 4.2 simulates a reversible machine and records the number $n$ of
completed steps in a suffix $a^n b^n$ over two fresh letters. A halting computation gives
only finitely many reachable words. For a nonhalting computation the proof uses a projection
onto the counter letters to rule out regularity.

Break out the simulation, including the intermediate states used to update the suffix.
Check the predecessor bound and termination of backward runs on **all** configuration words,
and the projection argument for the words produced during updates as well as between steps.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §4.1, Lemma 4.2, pp. 7–8, Figure 1 and Appendix A, p. 16 (proof).
