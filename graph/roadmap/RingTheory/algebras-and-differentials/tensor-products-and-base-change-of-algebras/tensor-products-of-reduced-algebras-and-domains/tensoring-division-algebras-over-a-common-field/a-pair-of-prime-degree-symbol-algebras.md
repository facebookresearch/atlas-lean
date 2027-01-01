# A pair of prime-degree division algebras with a zero divisor in their tensor product

Let $F$ be algebraically closed of characteristic zero and let $p$ be prime. Rowen and Saltman use two non-isogenous elliptic curves over $F$. Independent points of order $p$ on the first curve give cyclic quotients $E_2,E_3$; the second curve gives $E_1,E_4$ in the same way. Put $F_1=F(E_1\times E_2)$ and $F_2=F(E_3\times E_4)$, the function fields of the indicated products over $F$.

Use the parameters $a_i\in F(E_i)^\times$ from §4: on the first curve the cover of $E_2$ is given by adjoining a $p$-th root of $a_2$, and the divisor of $a_3$ is $p$ times a divisor representing the image on $E_3$ of the kernel generator of that cover. The construction on the second curve gives $a_1,a_4$ instead. View these functions in the product fields by pullback. The two degree-$p$ symbols in the theorem are

$$D_1=(a_1,a_2)_p\text{ over }F_1,\qquad D_2=(a_3,a_4)_p\text{ over }F_2.$$

**Theorem (Rowen–Saltman, 4.6).** Each of these two algebras is a division algebra over its indicated center. There exist nonzero $x,y\in D_1\otimes_F D_2$ with $xy=0$. The tensor product here uses the common field $F$, not either center.

## Depends on

- A division algebra is a nonzero associative algebra with identity in which every nonzero element has an inverse. Its center consists of the elements commuting with the whole algebra. [The dimension of a central simple algebra is a square](../../../../../Algebra/associative-algebras/dimension-of-a-central-simple-algebra-is-a-square.md) explains the degree convention: $\dim_{F_i}D_i=p^2$.
- For a field containing a primitive $p$-th root $\zeta$, the symbol $(a,b)_p$ is the cyclic algebra with generators $s,t$ satisfying $s^p=a$, $t^p=b$ and $ts=\zeta st$ (with a consistent choice of generator for the cyclic cover). Splitting means being a full matrix algebra over the coefficient field.
- [The universal property of the tensor product of modules](../../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) is used over $F$; `Algebra.TensorProduct.tmul_mul_tmul` gives $(u\otimes v)(u'\otimes v')=uu'\otimes vv'$. By [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../../Algebra/rings-and-fields/domain.md), the asserted zero product rules out a domain even without commutativity.
- The quotient maps above are isogenies with cyclic kernel; [Isogeny of elliptic curves](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md) gives the curve and function-field conventions. Non-isogenous means that there is no nonconstant isogeny between the two curves.
- [Every finite subgroup is the kernel of a separable isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)

## Proof depends on

Write $K=\operatorname{Frac}(F_1\otimes_F F_2)$ and $D_i'=D_i\otimes_{F_i}K$; the center tensor is a domain by [Field-with-domain tensor products over an algebraically closed field](../is-domain-of-is-alg-closed-of-field.md), and tensoring with $K$ localizes at its nonzero elements (arXiv v1, p. 1).

- Proposition 4.4 tests splitting by a homomorphism of Jacobians carrying a specified kernel point to a specified torsion point; Lemma 4.5 excludes such a map between the non-isogenous factors for each $D_i$, so the symbols are nonsplit and hence division in prime degree by [A simple Artinian ring is a full matrix ring](../../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-artinian.md).
- The symbols $(a_2,a_3)_p$ and $(a_1,a_4)_p$ constructed on the two respective pairs of quotients split, making $a_2$ a norm from $K(\sqrt[p]{a_3})$ and $a_4$ a norm from $K(\sqrt[p]{a_1})$ to $K$, by the prime-degree norm criterion in [Degree-two Galois symbol and cyclic algebras in the Brauer group](../../../../../AlgebraicGeometry/nonarchimedean-geometry/valuations-and-milnor-k-theory/hilbert-symbol-and-brauer-group-identification.md).
- These norms give embeddings of the same degree-$p$ field $K(\sqrt[p]{a_2a_4})$ in both $D_i'$ (see [Kummer theory for abelian extensions of exponent dividing n](../../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md) for the radical notation), so their tensor over $K$ contains the tensor square of a nontrivial separable field extension and has zero divisors, which give zero divisors before localization by clearing central denominators.

## Expansion

Formalize the two symbol algebras with their respective centers and distinguish scalar extension to $K$ in the proof from the tensor product over $F$ in the conclusion.

## Related results

- [Tensor products of domains over an algebraically closed field](../is-domain-of-is-alg-closed-of-finite-typ.md) treats commutative domains with one factor of finite type; the division algebras here are not commutative.

## Sources

- Louis Rowen and David J. Saltman, [*Tensor products of division algebras and fields*](https://doi.org/10.1016/j.jalgebra.2013.07.019), *Journal of Algebra* **394** (2013), 296–309. Locators for [arXiv:1106.5517v1](https://arxiv.org/abs/1106.5517v1): Question 0.1 and the fraction field of the tensor of the centers, p. 1; cyclic algebra and Jacobian criterion, §4, pp. 13–15; Proposition 4.4, Lemma 4.5, the symbol parameters and Theorem 4.6, p. 15.
