# Halting on the empty word is undecidable

Encode the [deterministic Turing machines with a left end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers as natural numbers, by a primitive recursive encoding with primitive recursive decoding. The set of such machines that [halt on the empty word](halting-on-the-empty-word.md) is not [decidable by a multi-stack machine](../../decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes the encoding of machines.

## Depends on

- [Deterministic Turing machines with a left end marker](turing-machines-with-a-left-end-marker.md)
- [Halting on the empty word](halting-on-the-empty-word.md)
- [Decidability by multi-stack machines](../../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-input halting in the recurrent network reductions](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md)
- [Decidability transfers along mapping reductions](../halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion adds a page, from a source that settles it, for a computable map that sends each single-tape machine of [Halting of a single-tape machine](tm0-halts-on.md), whose tape is infinite in both directions, to a deterministic Turing machine with a left end marker that halts on the empty word exactly when the single-tape machine halts on the empty word, and lists that page under Proof depends on.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.4, the paragraph after Corollary 33, p. 18, which recalls the result as well known.
- M. Sipser, *Introduction to the Theory of Computation*, third international edition, Cengage Learning, 2013, which the source cites for it (not read; unverified).
