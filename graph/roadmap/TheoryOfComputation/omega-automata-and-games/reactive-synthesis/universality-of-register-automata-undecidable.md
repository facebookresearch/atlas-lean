# Universality of nondeterministic register automata over finite data words is undecidable

No algorithm decides whether a nondeterministic register automaton accepts every finite data word.

**Theorem (Neven, Schwentick and Vianu).** Given a nondeterministic register automaton $A$ over finite data words, with labels from a finite alphabet and data from an infinite domain compared for equality, it is undecidable whether $L(A)$ contains every finite data word.

## Depends on

- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source below uses this theorem and refers for it to Neven, Schwentick and Vianu. A good expansion adds a page for register automata over finite data words and links the reduction proving undecidability.

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): the proof of Theorem 3.1, which cites the result.
- F. Neven, T. Schwentick and V. Vianu, "Finite state machines for strings over infinite alphabets", *ACM Transactions on Computational Logic* 5(3):403–435, 2004, as cited by the first source.
