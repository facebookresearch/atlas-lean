# Polynomial base change for integrable derivations

Fix a commutative base ring $k$ and a commutative $k$-algebra $A$ that is finitely generated as an algebra. Choose any set $J$ and write $L=k[t_j\mid j\in J]$ and $A_L=A\otimes_k L$.

For a positive integer $m$, a Hasse–Schmidt derivation of length $m$ over $k$ consists of $k$-linear maps $D_i:A\to A$ for $0\le i\le m$. They satisfy $D_0=\mathrm{id}_A$ and

$$
D_n(ab)=\sum_{i+j=n}D_i(a)D_j(b)\qquad(0\le n\le m).
$$

Write $\operatorname{IDer}_k(A;m)$ for the $A$-module of derivations that occur as $D_1$ in at least one such sequence. Define $\operatorname{IDer}_L(A_L;m)$ in the same way, using $L$-linear maps. For a $k$-derivation $\delta$, let $\widetilde\delta$ be its $L$-linear extension to $A_L$, given by $\widetilde\delta(a\otimes u)=\delta(a)\otimes u$.

For every finite integer $m\ge 1$, the map

$$
\Phi_m:L\otimes_k\operatorname{IDer}_k(A;m)\longrightarrow\operatorname{IDer}_L(A_L;m),\qquad
\lambda\otimes\delta\longmapsto\lambda\widetilde\delta
$$

is an isomorphism of $A_L$-modules. Moreover, $\operatorname{Leaps}_k(A)=\operatorname{Leaps}_L(A_L)$: an integer $s>1$ belongs to the first set precisely when $\operatorname{IDer}_k(A;s)\subsetneq\operatorname{IDer}_k(A;s-1)$, and the second set uses the same strict inclusion after base change. The isomorphism concerns first components, not a choice of a higher derivation extending each one.

## Depends on

- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md) specifies the hypothesis on $A$; for $L$ use [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), with variables indexed by the arbitrary set $J$ and each polynomial involving only finitely many of them.
- The first components form a [Submodule](../../../../Algebra/modules/submodule.md) of the ordinary $k$-derivations: the length-one product rule is $D_1(ab)=aD_1(b)+D_1(a)b$ (Definition 1.13 and Lemma 1.14(3), pp. 4–5).
- [Linear maps out of an extension of scalars](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/extension-of-scalars.md) identifies how the assignment $\delta\mapsto\widetilde\delta$ extends $L$-linearly in the source of $\Phi_m$ (§3.2, p. 10).
- [Scalar extension of Hasse–Schmidt derivations](scalar-extension-of-hasse-schmidt-derivations.md) extends a finite integral together with its first component.

## Proof depends on

- Since the monomials give $L$ a free $k$-basis, $L$ is projective and thus flat by [Projective semimodules are flat](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md), so Lemma 3.7(1) gives injectivity (§3.2, p. 11).
- Theorem 3.18 decomposes a length-$m$ higher derivation after polynomial base change so that its first component is a finite sum of monomial multiples of extended $m$-integrable derivations (pp. 16–17).
- Lemma 3.8 uses [Faithful flatness tested on nonzero modules](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithful-flatness-and-nonzero-modules.md) to detect whether the quotient of two successive integrability modules vanishes, giving the equality of leap sets (pp. 11 and 17).
- [Injectivity of integrable derivation base change](injectivity-of-integrable-derivation-base-change.md) applies because the polynomial coefficient ring is flat.
- [Monomial factorization of Hasse–Schmidt derivations on polynomial algebras](monomial-factorization-of-hasse-schmidt-derivations.md) gives the polynomial-algebra factorization underlying the quotient case.
- [Faithfully flat comparison of integrability leaps](faithfully-flat-comparison-of-integrability-leaps.md) reduces equality of leap sets to surjectivity of the finite-length comparison maps.

## Expansion


Scalar extension gives the comparison map, flatness gives injectivity, and faithful flatness detects leaps once surjectivity is established. The remaining step is to refine the monomial factorization for higher derivations preserving the ideal of a polynomial presentation and pass it to the quotient to prove surjectivity at each finite length.

## Sources

- María de la Paz Tirado Hernández, [*On the behavior of modules of $m$-integrable derivations in the sense of Hasse-Schmidt under base change*](https://doi.org/10.1016/j.aim.2020.107235), *Advances in Mathematics* **370** (2020), article 107235. Locators for [arXiv:1905.01704v1](https://arxiv.org/abs/1905.01704v1): commutative-ring convention and Definition 1.1, p. 2; Definition 1.13, Lemma 1.14 and Definition 1.15, pp. 4–5; base change and Lemmas 3.7–3.8, pp. 10–11; Theorem 3.18 and Corollary 3.19 with its proof, pp. 16–17.
- Related: [Leaps can occur only at powers of the characteristic](https://github.com/facebookresearch/atlas-lean/blob/b22c147934a564b9d7f5bd497ceb4980fea9ce2e/graph/roadmap/RingTheory/algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/hasse-schmidt-integrability-and-leaps/possible-leap-lengths.md) restricts the possible lengths in prime characteristic; it does not compare two base rings.
