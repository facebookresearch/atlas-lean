# An intersection test for tensoring an ideal inclusion with a quotient

Let $I$ and $J$ be ideals of a commutative ring $R$ with identity. Write $\iota:J\hookrightarrow R$ for the inclusion. The map

$$
1\otimes\iota:(R/I)\otimes_R J\longrightarrow (R/I)\otimes_R R
$$

is injective if and only if $I\cap J=IJ$. This tests one particular inclusion; there is no assumption that $I$ is pure or that $J$ has a finite generating set.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 04PS](https://stacks.math.columbia.edu/tag/04PS), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, opening proof paragraph of Lemma 10.108.2, which identifies the tensor of the ideal with the quotient of the ideal by the product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [injective_lTensor_quotient_iff_inf_eq_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Pure.lean#L43 "injective_lTensor_quotient_iff_inf_eq_mul").
