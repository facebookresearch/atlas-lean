# The tensor comparison surjects onto the completion of a finite module

Let $M$ be a finitely generated module over a commutative ring $R$ with identity and let $I$ be any ideal. Write $\widehat R$ and $\widehat M$ for the $I$-adic completions. The canonical $\widehat R$-linear map

$$
\widehat R\otimes_R M\longrightarrow\widehat M,\qquad b\otimes x\longmapsto b\,\widehat x,
$$

is surjective, where $\widehat x$ denotes the image of $x$ in $\widehat M$. No Noetherian hypothesis is imposed on $R$.

## Related results

- [Adic completion of a finite module by extension of scalars](https://github.com/facebookresearch/atlas-lean/blob/3f4a43c97b360db039ec26f1b8b809de026c8d08/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/completion-by-extension-of-scalars.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (22.21), p. 135, second assertion, and solution p. 235.
- The Stacks Project, [Commutative Algebra, Lemma 10.96.1 (Tag 0315)](https://stacks.math.columbia.edu/tag/0315), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (4), writing the factors in reverse order.
- Mathlib: [AdicCompletion.ofTensorProduct_surjective_of_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/AsTensorProduct.lean#L198 "AdicCompletion.ofTensorProduct_surjective_of_finite").
