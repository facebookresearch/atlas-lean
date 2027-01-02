# Source and model gap in the one-counter language-boundedness route

The published MFCS 2019 paper states that rational-resynchronizer synthesis for unary-output real-time one-way transducers and language-boundedness of one-counter automata are inter-reducible (Proposition 9), that one-counter language-boundedness is undecidable (Theorem 10), and hence that rational-resynchronizer synthesis is undecidable (Corollary 11). Its one-counter automaton is described only as a nondeterministic pushdown automaton with one stack symbol besides the bottom symbol. The paper does not fix, in one model, whether $\varepsilon$-steps are allowed, which counter updates a transition may make, or whether acceptance requires counter value $0$.

Those choices matter to the proof route. The synthesis-to-boundedness construction accepts with empty counter and records in finite control which partial output is ahead. The reverse construction makes one transducer output one letter per input letter and makes the other output two, zero or one letters on counter increment, decrement or no change. With initial counter $0$, and with the same outputs of two, zero and one letters on silent increments, decrements and neutral steps, the length of the second output minus that of the first is the final counter value plus the number of silent steps. Since the counter is nonnegative, equal lengths force final counter $0$ and no silent steps. Acceptance with empty counter alone does not give equal lengths: one increment that reads a letter followed by one silent decrement gives output lengths $2$ and $1$. The construction therefore needs a model without silent steps, or another rule for the output of silent steps, which must then be specified. The published language-boundedness problem also assumes $L(A)=\Omega^*$, but the OCA built from $(T_1,T_2)$ recognizes $\Omega^*$ only when $T_1\subseteq T_2$ classically, a condition the construction itself does not check.

The extended arXiv version supplies proofs that use empty-counter acceptance and a reduction from Minsky-machine boundedness, but it is explicitly the unrefereed location of an unpublished result. It also does not cite a proof of Minsky-machine boundedness for a precise machine model. Consequently these proofs provide context but do not settle a graph proof chain.

## Depends on

- [Real-time one-way transducers and rational resynchronizers](real-time-one-way-transducers-and-rational-resynchronizers.md)
- [Bounded-delay resynchronizers suffice for real-time one-way transducers](bounded-delay-resynchronizers-suffice-for-real-time-one-way-transducers.md)
- [One-counter automata and one-counter nets](../../../../undecidable-problems/extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)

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
