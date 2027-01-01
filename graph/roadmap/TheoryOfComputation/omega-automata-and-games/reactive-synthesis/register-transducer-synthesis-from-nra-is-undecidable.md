# Register transducer synthesis from nondeterministic register automata is undecidable

No algorithm decides whether a specification given by a nondeterministic register automaton over data words is realized by some register transducer, nor by one with at most $k$ registers for any fixed $k\ge1$.

**Theorem.** For [register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md):
1. $\mathrm{Real}(\mathrm{NRA},\mathrm{RT})$ is undecidable: no algorithm decides whether a specification given by a nondeterministic parity register automaton is realized by some register transducer;
2. for every fixed $k\ge1$, $\mathrm{Real}(\mathrm{NRA},\mathrm{RT}[k])$ is undecidable.

## Remarks

The source's claims beyond the statement above. For deterministic specification automata with input-driven outputs, in which every output transition tests the output datum for equality with some register, so that the output datum is the content of a register (the class $\mathrm{DRA}_{\mathrm{ido}}$, Definition 3.4, p. 22:10), unbounded synthesis is decidable, and ExpTime-complete (Theorem 3.7, p. 22:14). When the transducer's number of registers is fixed, synthesis is decidable in doubly exponential time for universal register automata (Theorem 4.6, p. 22:19) and for test-free nondeterministic register automata, whose input transitions test nothing and whose output transitions only output the content of a register (test $r^=$ for a register $r$, nothing stored) (Definition 4.8, p. 22:20, and Theorem 4.11, p. 22:22).

## Depends on

- [Register transducer synthesis from data-word specifications](register-transducer-synthesis-from-data-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds a page for the undecidability of universality of nondeterministic register
automata over finite data words, which the source credits to Neven, Schwentick and Vianu: no
algorithm decides, given a finite alphabet $\Sigma$ and a nondeterministic
[register automaton](../../automata-and-formal-languages/tree-weighted-and-data-automata/register-automata-on-data-words/part-01/part-01/register-automata-on-data-words.md)
$A$ over $\Sigma$, whether $A$ accepts every finite data word over $\Sigma$, where the data values
form that page's countably infinite set $\mathbb{A}$, compared only for equality. It links that page
under `## Proof depends on`.

## Sources

- Léo Exibard, Emmanuel Filiot and Pierre-Alain Reynier, "Synthesis of Data Word Transducers", *Logical Methods in Computer Science* 17(1), 2021, paper 22, doi:[10.23638/LMCS-17(1:22)2021](https://doi.org/10.23638/LMCS-17(1:22)2021); numbering of arXiv:1905.03538v5 ([arXiv](https://arxiv.org/abs/1905.03538v5)): Theorem 3.1 and its proof, p. 22:9 (where the source credits the undecidability of universality of nondeterministic register automata over finite data words to Neven, Schwentick and Vianu), Theorem 3.2, p. 22:9, Section 3.2 (Definition 3.4, p. 22:10, and Theorem 3.7, p. 22:14) and Section 4 (Theorem 4.6, p. 22:19 (credited by the source to Khalimov, Maderbacher and Bloem), Definition 4.8, p. 22:20, and Theorem 4.11, p. 22:22).
