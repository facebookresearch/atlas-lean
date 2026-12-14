# The completed inclusion of a filtration step has image the reduction kernel

Let $M$ be a module over a commutative ring $R$ with identity, $I$ an ideal, and $n\geq0$. Complete both $I^nM$ and $M$ with respect to $I$. Inside $\widehat M$, as $R$-submodules, one has

$$
\operatorname{im}\bigl(\widehat{I^nM}\longrightarrow\widehat M\bigr)
=\ker\bigl(\widehat M\longrightarrow M/I^nM\bigr).
$$

The first map is induced by inclusion, the second is the $n$th coordinate map, and the image on the left is viewed by restriction of scalars from $\widehat R$ to $R$.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.96.4 (Tag 0BNG)](https://stacks.math.columbia.edu/tag/0BNG), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for the short exact sequence with submodule $I^nM$ and quotient $M/I^nM$.
- The Stacks Project, [Commutative Algebra, Lemma 10.96.3 (Tag 05GG)](https://stacks.math.columbia.edu/tag/05GG), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (2) and proof, in the finitely generated ideal case for positive $n$. The declaration identifying image and kernel needs neither finite generation nor $n>0$.
- Mathlib: [AdicCompletion.restrictScalars_range_ofPowSMul_eq_ker_eval](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Completeness.lean#L114 "AdicCompletion.restrictScalars_range_ofPowSMul_eq_ker_eval").
