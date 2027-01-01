# Synthesis of rational resynchronizers for one-way transducers is undecidable

For real-time one-way transducers $T_1,T_2$, no algorithm decides whether there is a rational resynchronizer $R$ such that $T_1\subseteq_o R(T_2)$. Undecidability holds already when the output alphabet is unary and $T_1$ is functional.

## Depends on

- [Real-time one-way transducers and rational resynchronizers](real-time-one-way-transducers-and-rational-resynchronizers.md)
- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Proof depends on

- [Source and model gap in the one-counter language-boundedness route](one-counter-language-boundedness-route-source-model-gap.md)

## Remarks

For functional one-way transducers, rational-resynchronizer synthesis is decidable and equivalent to classical containment (MFCS 2019, Theorem 4). The same is true for finite-valued one-way transducers (Corollary 7). For unrestricted one-way transducers, classical containment is undecidable while origin containment without resynchronization is decidable; synthesis lies between them (pp. 69:10–69:11).

The undecidability instances use empty final outputs: the published Proposition 9 gives the unary-output reduction, and the detailed construction in the extended version, Proposition 12, makes $T_1$ output one letter per consumed input symbol and uses only transition outputs for $T_2$. Thus a transducer of these instances that accepts the empty input produces the empty output on it; whether it accepts the empty input depends on its initial state being accepting. This empty-input detail is taken from the unrefereed extended construction; it does not settle the blocked one-counter proof route.

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): Theorem 4 and Corollary 7 for the decidable cases; Proposition 9, Theorem 10 and Corollary 11 for undecidability, the unary output alphabet and functional left-hand transducer.
