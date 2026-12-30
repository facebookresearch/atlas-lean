# Emptiness of unary realtime alternating one-counter automata is undecidable

No algorithm decides whether a realtime alternating one-counter automaton whose input alphabet has a single letter accepts at least one input.

**Theorem.** The emptiness problem for unary [realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md) is undecidable: no algorithm decides, given an A1CA $A$ with input alphabet $\{u\}$, whether $A$ [accepts](a1ca-accepts.md) some word $u^m$ with $m \ge 0$.

## Depends on

- [Realtime alternating one-counter automata](realtime-alternating-one-counter-automata.md)
- [Acceptance by a realtime A1CA](a1ca-accepts.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Compilation to left-end halting form](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/compilation-to-left-end-halting-form.md)
- [A unary A1CA detects when a Turing machine halts in exactly n steps](unary-a1ca-checks-halting-runs-backwards.md)
- [Empty-input halting in the recurrent network reductions](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. For one-way pushdown automata the emptiness problem is decidable and the universality problem is undecidable; emptiness is undecidable for pushdown automata whose branching is only universal, and for realtime A1CAs over arbitrary input alphabets whose states are all universal. The source states these as known facts, without proof.

## Expansion

The compiler linked above gives the required normalisation as a result derived here.
This page stays planned until a source proving the normalisation has been read or an editor
accepts the derivation.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering and pages of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Section 1, p. 22:2 (the comparison with pushdown automata and with A1CAs having only universal states), and Theorem 2.1 with its proof, pp. 22:3–22:4 (the reduction from halting on the empty input).
