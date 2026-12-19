# Faithfully flat base change preserves regularity

Let $R\to S$ be a faithfully flat homomorphism of commutative rings with identity. Let $M$ be an $R$-module, $N$ an $S$-module with compatible $R$-action, and $u:M\to N$ an $R$-linear map for which $s\otimes m\mapsto s\,u(m)$ identifies $S\otimes_R M$ with $N$ as an $S$-module. If $a_1,\ldots,a_n$ is regular on $M$, the sequence of its images is regular on $N$, including the condition that the final quotient of $N$ is nonzero.

## Related results

- [Flat base change preserves weak regularity](weak-regularity-after-flat-base-change.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Lemma 10.68.5 (Tag 00LM)](https://stacks.math.columbia.edu/tag/00LM), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the forward implication for regular sequences under a flat local homomorphism. Its proof invokes faithful flatness. The declaration assumes faithful flatness directly, with no locality assumption, and asserts preservation.
- Mathlib: [RingTheory.Sequence.IsRegular.of_faithfullyFlat_of_isBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/Flat.lean#L86 "RingTheory.Sequence.IsRegular.of_faithfullyFlat_of_isBaseChange").
