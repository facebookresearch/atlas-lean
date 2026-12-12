# Source and model gap in the one-counter language-boundedness route

The published MFCS 2019 paper states that rational-resynchronizer synthesis for unary-output real-time one-way transducers and language-boundedness of one-counter automata are inter-reducible (Proposition 9), that one-counter language-boundedness is undecidable (Theorem 10), and hence that rational-resynchronizer synthesis is undecidable (Corollary 11). Its one-counter automaton is described only as a nondeterministic pushdown automaton with one stack symbol besides the bottom symbol. The paper does not fix, in one model, whether $\varepsilon$-steps are allowed, which counter updates a transition may make, or whether acceptance requires counter value $0$.

Those choices matter to the proof route. The synthesis-to-boundedness construction accepts with empty counter and records in finite control which partial output is ahead. The reverse construction makes one transducer output one letter per input letter and makes the other output two, zero or one letters on counter increment, decrement or no change. These output lengths agree only for runs whose net counter change is $0$ and whose counter steps are synchronized with input letters. The published language-boundedness problem also assumes $L(A)=\Omega^*$, while the synthesis-to-boundedness construction has that property only under the classical containment condition it is intended to decide.

The extended arXiv version supplies proofs that use empty-counter acceptance and a reduction from Minsky-machine boundedness, but it is explicitly the unrefereed location of an unpublished result. It also does not cite a proof of Minsky-machine boundedness for a precise machine model. Consequently these proofs provide context but do not settle a graph proof chain.

## Depends on

- [Real-time one-way transducers and rational resynchronizers](real-time-one-way-transducers-and-rational-resynchronizers.md)
- [Bounded-delay resynchronizers suffice for real-time one-way transducers](bounded-delay-resynchronizers-suffice-for-real-time-one-way-transducers.md)
- [One-counter automata and one-counter nets](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)
- [Recursive functions are the Turing-computable functions](../../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/turing-recursive-equiv.md)

## Expansion

A source-settled expansion should:

1. fix one one-counter-automaton model, including acceptance, $\varepsilon$-steps and permitted counter updates;
2. state each reduction as a computable map and prove what it preserves, including the universal-language input restriction;
3. reconcile the output-length construction with the chosen acceptance and transition conventions; and
4. cite a published proof that boundedness is undecidable for a precise counter-machine model, then align the Minsky-to-OCA reduction with that model.

Until those items have settling sources, this node blocks the proof decomposition of synthesis undecidability rather than presenting the reductions or one-counter undecidability as established pages.

## Sources

- S. Bose, S. N. Krishna, A. Muscholl, V. Penelle and G. Puppis, “On Synthesis of Resynchronizers for Transducers”, in *44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019)*, LIPIcs 138, paper 69, pp. 69:1–69:14, 2019, doi:[10.4230/LIPIcs.MFCS.2019.69](https://doi.org/10.4230/LIPIcs.MFCS.2019.69): pp. 69:10–69:11, Proposition 9, Theorem 10 and Corollary 11.
- The extended version, arXiv:1906.08688v2, pp. 16–18, Proposition 12 and Theorem 13, contains the unrefereed reduction details described above; it is context for the gap, not a settling source for this node.
