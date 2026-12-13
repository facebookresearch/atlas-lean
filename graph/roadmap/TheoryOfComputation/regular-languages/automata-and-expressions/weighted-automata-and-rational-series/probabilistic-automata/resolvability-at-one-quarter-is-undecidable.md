# Stochastic resolvability of NFAs is undecidable at threshold one quarter

No algorithm decides, given a nondeterministic finite automaton $\mathcal{A}$ (its alphabet, states, initial state, accepting states and transitions are part of the input), whether $\mathcal{A}$ is [$\tfrac{1}{4}$-resolvable](stochastic-resolvers-and-lambda-resolvability.md).

## Depends on

- [Stochastic resolvers and λ-resolvability](stochastic-resolvers-and-lambda-resolvability.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality at one half and quarter-resolvability of a super-automaton with properties C.1 to C.3](quarter-resolvability-iff-universality.md)
- [Super-automata with properties C.1 to C.3 for simple probabilistic automata](super-automata-for-simple-probabilistic-automata.md)
- [Universality at one half is undecidable for simple probabilistic automata](universality-of-simple-probabilistic-automata.md)
- [Universality of nondeterministic finite automata is PSPACE-complete](../../decision-problems-for-finite-automata/universality-of-finite-automata-is-pspace-complete.md)

## Proof outline

Given a simple probabilistic automaton $\mathcal{P}$ with underlying NFA $\mathcal{A}$, first decide whether $\mathcal{A}$ is universal. If it is not, $\mathcal{P}_{\ge 1/2}$ is not universal. If it is, build a super-automaton $\mathcal{A}'$ with properties C.1 to C.3; then $\mathcal{A}'$ is $\tfrac{1}{4}$-resolvable exactly when $\mathcal{P}_{\ge 1/2}$ is universal, so a procedure that decides $\tfrac{1}{4}$-resolvability would decide universality at one half for simple probabilistic automata.

## Remarks

The source's claims beyond the statement above. The source states: "Theorem 2. The λ-resolvability problem is undecidable for NFA." (Section 3), and the construction it gives has the property that "A′ is 1/4-resolvable if and only if P≥1/2 is universal" (Section 3, before Lemma 3). It states the extension to infinite words: "We show that checking λ-resolvability is undecidable already for NFA, on finite words, and therefore also for automata on infinite words regardless of the accepting condition." (Section 1, "Our Contributions"; the extension for weak Büchi automata is Theorem 21 in Appendix A.1). It contrasts the general case with finitely ambiguous automata: "Theorem 20. It is decidable whether an FNFA is λ-resolvable." (Section 6).

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32, in the numbering of the published version: Section 3, Theorem 2 with its proof sketch (the reduction from universality of simple PFAs at one half to $\tfrac{1}{4}$-resolvability of an NFA, with the assumption $L(\mathcal{A}) = \Sigma^*$, justified by the decidability of NFA universality) and Lemma 3; Section 1, "Our Contributions"; Section 6, Theorem 20; Appendix A.1, Theorem 21.
