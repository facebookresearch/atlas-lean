# Register transducer synthesis from universal register automata is undecidable

No algorithm decides whether a specification given by a universal register automaton over data words is realized by some register transducer with any number of registers.

**Theorem.** $\mathrm{Real}(\mathrm{URA},\mathrm{RT})$ is undecidable: there is no algorithm that, given a [specification](register-transducer-synthesis-from-data-word.md) defined by a universal parity register automaton, decides whether some register transducer, with no bound on its number of registers, realizes it.

In contrast, bounded synthesis from URA specifications, with a fixed bound $k$ on the registers of the transducer, is decidable (Khalimov, Maderbacher and Bloem; the source gives a generic proof), so the undecidability is specific to the unbounded problem, which answers a question they left open.

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A specification built from a universal register automaton is realizable exactly when the automaton accepts some finite word](a-ura-specification-realizable-exactly-when-a-finite-word-ura-is-nonempty.md)

## Expansion

- Prove that emptiness of universal register automata over finite data words is undecidable (used without proof in Exibard, Filiot and Reynier, proof of Theorem 3.3, citing Neven, Schwentick and Vianu).
- Prove that the relation $S_1$ of [the infinitely-often echo page](the-infinitely-often-copy-specification-is-not-realizable.md) is recognized by a universal parity register automaton with one register (Exibard, Filiot and Reynier, proof of Theorem 3.3).
- Prove that universal register automata are closed under union (used without proof in Exibard, Filiot and Reynier, proof of Theorem 3.3, citing Kaminski and Francez).
- Prove that the specification $S$ of [the reduction](a-ura-specification-realizable-exactly-when-a-finite-word-ura-is-nonempty.md) has total domain (stated without proof in Exibard, Filiot and Reynier, proof of Theorem 3.3).
- Prove that $S$ is recognized by a universal register automaton (Exibard, Filiot and Reynier, proof of Theorem 3.3).
- Prove that a universal register automaton recognizing $S$ is computable from $A$ (not covered in Exibard, Filiot and Reynier).

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): Theorem 3.3 and its proof; Section 4.2 (bounded synthesis for URA specifications).
