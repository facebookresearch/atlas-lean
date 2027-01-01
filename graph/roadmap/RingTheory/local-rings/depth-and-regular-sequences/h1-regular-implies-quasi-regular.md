# An H1-regular sequence on a module is quasi-regular

Let $R$ be a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), $M$ an $R$-[module](../../../Algebra/modules/module.md), $r \geq 0$ an integer, and
$f_1, \ldots, f_r \in R$. If $f_1, \ldots, f_r$ is $M$-$H_1$-regular, that is, the degree-one
[homology module](../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md) of the [Koszul complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/koszul-complexes-of-finite-families/family-complex.md)
with coefficients in $M$ vanishes:

$$
H_1\big(K_\bullet(f_1, \ldots, f_r) \otimes_R M\big) = 0,
$$

then $f_1, \ldots, f_r$ is $M$-quasi-regular.

## Expansion

- Define the tensor product $N \otimes_R M$ of $R$-modules.
- Define $M$-quasi-regular sequences (Stacks Tag 061P).
- Prove that $M$-$H_1$-regularity of $f_1, \ldots, f_{r-1}, f$ and of $f_1, \ldots, f_{r-1}, g$ gives it for $f_1, \ldots, f_{r-1}, fg$ (Stacks Tag 062G).
- Prove that $M$-$H_1$-regularity is preserved under flat base change (Stacks Tag 062H).
- Prove that an invertible change of basis of $f_1, \ldots, f_r$ gives an isomorphic Koszul complex (Stacks Tag 0625).

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Family Complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/koszul-complexes-of-finite-families/family-complex.md)
- [Homology modules of a chain complex of $R$-modules](../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.31 (Koszul regular sequences), Tag 062I, <https://stacks.math.columbia.edu/tag/062I>.
- The Stacks Project, version a04446e (28 July 2026), Section 15.31 (Koszul regular sequences), Definition, Tag 062E, <https://stacks.math.columbia.edu/tag/062E>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.69 (Quasi-regular sequences), Definition, Tag 061P, <https://stacks.math.columbia.edu/tag/061P>.
