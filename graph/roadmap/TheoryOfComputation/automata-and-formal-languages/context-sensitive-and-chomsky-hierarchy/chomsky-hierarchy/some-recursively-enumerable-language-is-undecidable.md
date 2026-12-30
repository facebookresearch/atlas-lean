# Some recursively enumerable language without the empty word is undecidable

**Theorem.** There are a finite nonempty alphabet $\Sigma$, with a primitive recursive coding of its letters by natural numbers (words over $\Sigma$ are coded as lists of letters), and a language $L \subseteq \Sigma^*$ that does not contain the empty word and is [Turing-acceptable](turing-acceptance-by-halting.md) (recursively enumerable), such that no multi-stack machine [decides](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) membership in $L$.

## Depends on

- [Turing acceptance by halting on the input word](turing-acceptance-by-halting.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links pages stating that some Turing-acceptable language over a finite alphabet is undecidable, which the source uses without a proof or a reference (p. 17); that removing the empty word from a Turing-acceptable language leaves it Turing-acceptable; and that changing whether the empty word belongs to a language does not change whether a multi-stack machine decides it. The nearest result on the graph is that [the halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): the set of input words on which one such machine halts is not decidable by a multi-stack machine; that page does not state that the set is recursively enumerable.

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, *Reconciling Lambek's restriction, cut-elimination and substitution in the presence of exponential modalities*, Journal of Logic and Computation 30(1) (2020) 239–256, <https://doi.org/10.1093/logcom/exaa010> (not read; unverified). Read as arXiv:1608.02254v2, <https://arxiv.org/abs/1608.02254v2>, whose numbering is used: §8, p. 16 (generative grammars generate exactly the recursively enumerable languages without the empty word) and p. 17 (the sentence before Theorem 10, which uses the existence of undecidable recursively enumerable languages without a proof or a reference). Kanovich, Kuznetsov and Scedrov supply the existence of undecidable recursively enumerable languages (p. 17); the restriction to a language without the empty word is derived here.
