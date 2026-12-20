# Removing the first element of a regular sequence

Let $R$ be a commutative ring with identity, $M$ an $R$-module, $a\in R$, and $\mathbf b$ a finite ordered list of elements of $R$. The list formed by placing $a$ before $\mathbf b$ is regular on $M$ if and only if multiplication by $a$ on $M$ is injective and $\mathbf b$ is regular on the quotient $R$-module $M/aM$. The list $\mathbf b$ may be empty.

## Related results

- [Regular sequence on a module](../../regular-sequence.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Definition 10.68.1 (Tag 00LF)](https://stacks.math.columbia.edu/tag/00LF), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the successive-quotient and final nonvanishing conditions.
- The Stacks Project, *Commutative Algebra*, [Lemma 10.68.9 (Tag 07DV)](https://stacks.math.columbia.edu/tag/07DV), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the proof, where the tail is tested on the quotient by the first element.
- Mathlib: [RingTheory.Sequence.isRegular_cons_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/RegularSequence.lean#L248 "RingTheory.Sequence.isRegular_cons_iff").
