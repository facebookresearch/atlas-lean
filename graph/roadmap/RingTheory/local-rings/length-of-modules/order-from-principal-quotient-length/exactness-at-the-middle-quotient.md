# Multiplication and reduction are exact at the middle quotient

Let $I$ be an ideal of a commutative ring $R$ with identity and $b\in R$. Consider the sequence of $R$-modules

$$R/I\xrightarrow{\,r+I\mapsto br+bI\,}R/(bI)\xrightarrow{\,r+bI\mapsto r+(b)\,}R/(b).$$

The image of the first arrow equals the kernel of the second in $R/(bI)$. No nonzerodivisor assumption is needed for exactness at this middle term.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.121.1, Tag 02MC](https://stacks.math.columbia.edu/tag/02MC), proof, for the middle term of the principal-ideal sequence with regular factors; the pinned exactness statement permits an arbitrary ideal and multiplier.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.exact_mulQuot_quotOfMul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L92 "Ideal.exact_mulQuot_quotOfMul").
