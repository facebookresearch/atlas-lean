# Flat base change preserves weak regularity

Let $R\to S$ be a homomorphism of commutative rings with identity, with $S$ flat as an $R$-module. Let $M$ be an $R$-module, and give an $S$-module $N$ its compatible $R$-module structure. Suppose $u:M\to N$ is $R$-linear and the induced map $S\otimes_R M\to N$, $s\otimes m\mapsto s\,u(m)$, is an isomorphism. If $\mathbf a$ is a finite sequence weakly regular on $M$, then the images of its entries in $S$, in the same order, are weakly regular on $N$.

## Sources

- The Stacks Project, *Commutative Algebra*, [Definition 10.68.1 (Tag 00LF)](https://stacks.math.columbia.edu/tag/00LF), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the ensuing paragraph discusses preservation under localization for the convention without the nonvanishing condition.
- The Stacks Project, *Commutative Algebra*, [Lemma 10.68.5 (Tag 00LM)](https://stacks.math.columbia.edu/tag/00LM), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for the forward implication on regular sequences for a flat local homomorphism of local rings. The declaration here assumes only flatness and concludes only weak regularity.
- Mathlib: [RingTheory.Sequence.IsWeaklyRegular.of_flat_of_isBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/Flat.lean#L34 "RingTheory.Sequence.IsWeaklyRegular.of_flat_of_isBaseChange").
