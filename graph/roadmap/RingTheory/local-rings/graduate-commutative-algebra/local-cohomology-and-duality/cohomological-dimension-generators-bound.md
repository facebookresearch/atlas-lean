# Bound on cohomological dimension by number of generators

For a [commutative ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $A$ and a [finitely generated](../../../modules/finitely-generated-module.md) [ideal](../../../commutative-rings/ideals-and-ideal-operations/ideal.md) $I \subset A$, write $Y = V(I) \subset \operatorname{Spec}(A)$ for the Zariski-closed subset of [prime ideals](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) containing $I$, and let $R\Gamma_Y \colon D(A) \to D(A)$ denote the right adjoint to including complexes with $I$-power-torsion cohomology (every element annihilated by some power of $I$). Define the cohomological dimension $\operatorname{cd}(A, I)$ as the least integer $d \ge -1$ above which $H^i_Y(A) = H^i(R\Gamma_Y(A))$ vanishes for all $i > d$.

For any integer $r \ge 0$, if $r$ elements $f_1, \ldots, f_r \in A$ cut out the same closed subset $V(f_1, \ldots, f_r) = V(I)$ in $\operatorname{Spec}(A)$, then $\operatorname{cd}(A, I) \le r$.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [The derived category of an abelian category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Support of a module](../../../modules/module-support.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)

## Expansion

- Prove the extended Čech formula for derived local cohomology: whenever $f_1, \ldots, f_r \in A$ generate $I$ and $Z = V(I)$, taking the [derived tensor product](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md) with the length-$r$ Čech complex $(A \to \prod_{i_0} A_{f_{i_0}} \to \prod_{i_0 < i_1} A_{f_{i_0}f_{i_1}} \to \cdots \to A_{f_1\cdots f_r})$ computes $R\Gamma_Z(K)$ functorially for $K$ in the [derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md) $D(A)$ (The Stacks project authors, 2026, Dualizing Complexes, Tag 0A6R).
- Prove that an $A$-[module](../../../../Algebra/modules/module.md) is $I$-power torsion (every element is killed by some power of $I$) if and only if its [support](../../../modules/module-support.md) is contained in $V(I)$ (The Stacks project authors, 2026, More on Algebra, Tag 0953).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 51.4 (Cohomological dimension), Definition 51.4.2, Lemma 51.4.1, Lemma 51.4.3.
- The Stacks Project, version a04446e (28 July 2026), Dualizing Complexes, Lemma ([Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)); More on Algebra, Lemma ([Tag 0953](https://stacks.math.columbia.edu/tag/0953)).
