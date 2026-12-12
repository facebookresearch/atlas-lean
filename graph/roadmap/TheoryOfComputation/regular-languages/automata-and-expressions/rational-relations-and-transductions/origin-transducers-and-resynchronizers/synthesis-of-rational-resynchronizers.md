# Synthesis of rational resynchronizers for one-way transducers is undecidable

For one-way transducers $T_1,T_2$, the rational-resynchronizer synthesis problem asks whether there is a rational resynchronizer $R$ such that $T_1\subseteq_o R(T_2)$: every origin graph of $T_1$ is obtained by applying $R$ to an origin graph of $T_2$ with the same input and output words.

No algorithm decides this problem for real-time one-way transducers. Undecidability holds already when the output alphabet is unary and $T_1$ is functional.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Rational relations and transducers](../rational-relations-and-transducers.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rational-resynchronizer synthesis and one-counter language-boundedness are inter-reducible](rational-resynchronizer-synthesis-and-language-boundedness-are-inter-reducible.md)
- [Language-boundedness of one-counter automata is undecidable](language-boundedness-of-one-counter-automata-is-undecidable.md)

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Proposition 9, Theorem 10 and Corollary 11. The corresponding numbering in the extended version, arXiv:1906.08688v2, is Proposition 12, Theorem 13 and Corollary 14.
