# Register transducer synthesis from universal register automata is undecidable

No algorithm decides whether a specification given by a universal register automaton over data words is realized by some register transducer with any number of registers.

**Theorem.** $\mathrm{Real}(\mathrm{URA},\mathrm{RT})$ is undecidable: there is no algorithm that, given a [specification](register-transducer-synthesis-from-data-word.md) defined by a universal parity register automaton, decides whether some register transducer, with no bound on its number of registers, realizes it.

## Remarks

The source's claims beyond the statement above. For transducers with a fixed bound on their registers, synthesis from universal register automata is decidable in doubly exponential time (Theorem 4.6, p. 22:19).

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds a page stating that no algorithm decides whether a [register automaton](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/register-automata-on-data-words.md) read with universal semantics, accepting a finite data word when every run on it ends in a final location, accepts some finite data word. It also adds pages for two facts for which the source's proof cites Kaminski and Francez: the union of two specifications recognized by universal register automata is recognized by one, and an automaton as above accepts every finite data word obtained from a word it accepts by an injective renaming of data that leaves the initial contents of its registers unchanged.

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): Theorem 3.3 and its proof, pp. 22:9–22:10 (where the source states that the theorem answers a question left open by Khalimov, Maderbacher and Bloem, and credits the undecidability of universality of nondeterministic register automata over finite data words to Neven, Schwentick and Vianu); Theorem 4.6, p. 22:19 (credited by the source to Khalimov, Maderbacher and Bloem).
