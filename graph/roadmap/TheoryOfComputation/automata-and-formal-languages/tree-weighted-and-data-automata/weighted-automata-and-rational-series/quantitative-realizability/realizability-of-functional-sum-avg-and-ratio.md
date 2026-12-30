# Realizability of functional Sum-, Avg- and Ratio-automata is undecidable

No algorithm decides whether the controller wins the quantitative realizability game defined by a functional weighted
automaton with sum, average or ratio measure.

**Theorem.** Let $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$. The problem of
[Quantitative language realizability](quantitative-language-realizability.md) for functional $V$-automata
([Functional weighted automaton](functional-weighted-automaton.md)) over finite alphabets is undecidable.

For deterministic $V$-automata the problem is decidable. The discounted-sum case is left open by the source.

## Depends on

- [Functional weighted automaton](functional-weighted-automaton.md)
- [Quantitative language realizability](quantitative-language-realizability.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-register Minsky programs and finite-run reachability](../../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Two-counter machines are universal](../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Functionality, run by run](../part-02/functional-iff.md)
- [Value of a functional automaton](../part-02/quant-lang-eq-run-value.md)
- [Undefined values](../part-02/quant-lang-eq-bot-iff.md)
- [Terminated words](../part-02/terminated-of-is-accepting-run.md)
- [Positive ratio denominators](../part-02/ratio-cost-pos.md)

## Expansion

The missing proof prerequisites are:

- Correctness of the cheat signals for false zero tests, decrements at zero and invalid instruction sequences, and
  functionality of the resulting automata (Section 5.1).
- Effective reductions from halting of deterministic two-counter machines with both counters initially zero to
  realizability at threshold $0$ for functional Sum- and Avg-automata.
- An effective conversion from functional Avg-automata to functional Ratio-automata that preserves the winning controller
  strategies at the corresponding thresholds.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14, 2015, doi:[10.2168/LMCS-11(3:14)2015](https://doi.org/10.2168/LMCS-11(3:14)2015). Numbering of the version read, arXiv:1111.0862v4: Theorem 5.1 (undecidability), Theorem 5.2 (deterministic automata) and the encoding in Section 5.1.
