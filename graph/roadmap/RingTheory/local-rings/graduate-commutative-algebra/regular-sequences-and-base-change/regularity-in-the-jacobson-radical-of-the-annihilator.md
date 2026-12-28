# When weak regularity already gives a nonzero final quotient

Let $M$ be a nonzero finitely generated module over a commutative ring $R$ with identity. Suppose every entry of a finite list $\mathbf a$ lies in the intersection of all maximal ideals of $R$ that contain $\operatorname{Ann}_R(M)$. Then $\mathbf a$ is regular on $M$ if and only if it is weakly regular on $M$.

## Related results

- [Nakayama's lemma for finitely generated submodules](../../nakayama-lemma.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (23.4), p. 139, for the automatic nonvanishing condition in the semilocal setting, with Nakayama’s lemma (10.11), p. 61. The declaration allows a nonzero finite module over any commutative ring and uses the Jacobson radical of its annihilator.
- Mathlib: [RingTheory.Sequence.isRegular_iff_isWeaklyRegular_of_subset_jacobson_annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Regular/RegularSequence.lean#L505 "RingTheory.Sequence.isRegular_iff_isWeaklyRegular_of_subset_jacobson_annihilator").
