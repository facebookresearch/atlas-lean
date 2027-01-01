# The Tor test for the Landweber filtration quotients

Fix a prime $p$. Let $A=BP_*=\mathbb Z_{(p)}[v_1,v_2,\ldots]$ be the
[Brown–Peterson coefficient ring](../../brown-peterson-spectrum.md), put
$v_0=p$ and write $I_n=(v_i\mid 0\leq i<n)$ for $n\geq 0$. In particular,
$I_0=(0)$. Let $M$ be any integer-graded $A$-module. The following
conditions are equivalent:

1. For every integer $n\geq 0$, multiplication by $v_n$ on $M/I_n M$ is injective.
2. For every integer $n\geq 0$, $\operatorname{Tor}_1^A(M,A/I_n)=0$.

Here Tor is computed on the underlying $A$-modules, not in the category
of comodules.
The first condition starts with injectivity of $p$ on $M$ and imposes no
nonvanishing requirement on the quotients $M/I_n M$.

## Depends on

- [The Brown–Peterson spectrum](../../brown-peterson-spectrum.md)
- [Integer-graded modules](../../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Quotient rings](../../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Tor by deriving the second tensor factor](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/tor-by-deriving-the-second-tensor-factor/statement.md)

## Proof depends on

- [Morava–Landweber invariant prime ideal theorem](invariant-prime-ideals.md), for the short exact sequences given by multiplication by $v_n$.
- [Exact sequence of left derived functors](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/left-derived-functors/left-derived-functors-from-projective-resolution/ldlong-sequence-exact.md)
- [Right exactness of tensor products](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Tensor products of surjective maps](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md)
- [Identification of the degree-zero derived bifunctor](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/left-derived-functors/zero-naturality/left-derived-bifunctor-zero-iso-self.md), applied with the variable being resolved first.
- [Tensoring a module with a quotient of its base ring](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., online revision of April 29, 2026, §4.2, first paragraph of p. 116, for the two forms of the test, and Theorem 4.3.2(c), p. 118, for the multiplication sequences.
- J. Lurie, [*Flat Modules over MFG*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture15.pdf), Harvard Math 252x, Lecture 15 (April 27, 2010), Remark 10, for the convention on zero quotients.
