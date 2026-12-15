# An H1-regular sequence on a module is quasi-regular

Let $R$ be a ring, $M$ an $R$-module, $r \geq 0$ an integer, and
$f_1, \ldots, f_r \in R$. If $f_1, \ldots, f_r$ is $M$-$H_1$-regular, that is,
the [Koszul complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes-of-finite-families/family-complex.md)
with coefficients in $M$ satisfies

$$
H_1\big(K_\bullet(f_1, \ldots, f_r) \otimes_R M\big) = 0,
$$

then $f_1, \ldots, f_r$ is $M$-quasi-regular.

## Expansion

- Define $M$-$H_1$-regular sequences (Stacks Tag 062E).
- Define $M$-quasi-regular sequences (Stacks Tag 061P).
- Prove preservation of $M$-$H_1$-regularity when the last element is replaced by a positive power, as cited in the proof of Stacks Tag 062I.
- Prove preservation of $M$-$H_1$-regularity under flat base change, as cited in the proof of Stacks Tag 062I.
- Prove invariance of Koszul homology under an invertible change of basis, as cited in the proof of Stacks Tag 062I.
- Prove the coefficient criterion for quasi-regularity using vanishing first Koszul homology, tensoring with $R/J$ for $J=(f_1,\ldots,f_r)$, powers of the last element, and the change of basis over $R[x_1,\ldots,x_r,1/x_r]$ in the proof of Stacks Tag 062I.

## Depends on

- [Family Complex](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes-of-finite-families/family-complex.md)

## Proof depends on

- Exactness from vanishing first Koszul homology and tensoring with $R/J$ (Stacks Tag 062I, proof).
- Preservation of $M$-$H_1$-regularity when the last element is replaced by a positive power (cited in the proof of Stacks Tag 062I).
- Preservation of $M$-$H_1$-regularity under flat base change (cited in the proof of Stacks Tag 062I).
- Change of basis for the Koszul complex (cited in the proof of Stacks Tag 062I).
- The coefficient argument over $R[x_1,\ldots,x_r,1/x_r]$ (Stacks Tag 062I, proof).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.31 (Koszul regular sequences), Tag 062I, <https://stacks.math.columbia.edu/tag/062I>.
- The Stacks Project, version a04446e (28 July 2026), Section 15.31 (Koszul regular sequences), Definition, Tag 062E, <https://stacks.math.columbia.edu/tag/062E>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.69 (Quasi-regular sequences), Definition, Tag 061P, <https://stacks.math.columbia.edu/tag/061P>.
