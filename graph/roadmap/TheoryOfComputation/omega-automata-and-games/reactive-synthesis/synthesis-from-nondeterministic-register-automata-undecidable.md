# Register transducer synthesis from nondeterministic register automata is undecidable

No algorithm decides whether a specification given by a nondeterministic register automaton over data words is realized by some register transducer, nor by one with at most $k$ registers for any fixed $k\ge1$.

**Theorem.** For [register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md):
1. $\mathrm{Real}(\mathrm{NRA},\mathrm{RT})$ is undecidable: no algorithm decides whether a specification given by a nondeterministic parity register automaton is realized by some register transducer;
2. for every fixed $k\ge1$, $\mathrm{Real}(\mathrm{NRA},\mathrm{RT}[k])$ is undecidable.

For deterministic specification automata with input-driven outputs, in which every output transition tests the output datum for equality with some register (so the output datum is the content of a register), unbounded synthesis is decidable (the class $\mathrm{DRA}_{\mathrm{ido}}$ of Definition 3.4 of the source), and the source's bounded-synthesis results for URA specifications and for test-free NRA specifications are decidable as well; the undecidability above comes from nondeterminism with data.

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of register automata reduces to register transducer synthesis](register-automata-universality-reduces-to-synthesis.md)
- [Universality of nondeterministic register automata over finite data words is undecidable](universality-of-register-automata-undecidable.md)

## Proof sketch

By the lemma, a nondeterministic register automaton is universal if and only if the computed specification is realizable by a register transducer, and also if and only if it is realizable by one with $k$ registers, for any fixed $k \ge 1$, since the identity uses one register. Universality is undecidable, so both realizability problems are undecidable (Theorems 3.1 and 3.2 of the source).

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): Theorem 3.1 and its proof, Theorem 3.2, the decidable subclass of Section 3.2 and the bounded-synthesis results of Section 4.
