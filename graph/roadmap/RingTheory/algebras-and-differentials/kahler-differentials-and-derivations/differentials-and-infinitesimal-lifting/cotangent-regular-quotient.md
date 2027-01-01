# The cotangent complex of a regular quotient

Let $P$ be a commutative ring and $I=(f_1,\ldots,f_c)$ a proper ideal,
where each $f_i$ acts injectively on $P/(f_1,\ldots,f_{i-1})$. For
$A=P/I$, how far does the low-degree conormal computation extend for
this finite regular sequence?

## Expansion

1. What is needed to show that the full $L_{A/P}$ is represented by
   $(I/I^2)[1]$, not just to compare its first two degrees? Where do the
   regularity hypotheses enter, and where is freeness over $A$ used?
2. Which Tor-vanishing and polynomial computations would support such
   an identification? Can one use Koszul exactness without imposing
   extra finiteness conditions on $P$?
3. How would the classes of the $f_i$ identify the degree $-1$ term
   with $A^{\oplus c}$? What happens for the empty sequence?

## Depends on

- [Low cotangent homology of a surjection](cotangent-surjection.md)
- [Regular sequences](../../../local-rings/regular-sequence.md)
- [Conormal bases for finite weakly regular families](../../conormal-modules-and-cotangent-complexes/conormal-bases-from-finite-weakly-regular-sequen/weak-regular-family-cotangent-basis.md)

## Proof depends on

- [Koszul exactness in positive degrees](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/koszul-complexes/positive-degree-exactness-of-weakly-regular-kosz/family-exact-cycles-of-is-weakly-regular.md)
- [Ordinary base change under Tor independence](cotangent-tor-independent.md)
- [The transitivity triangle of a tower](cotangent-transitivity.md)
- [The cotangent complex of a polynomial algebra](cotangent-polynomial-algebras.md)

## Sources

- ATLAS, `Ideal.weakRegularFamilyCotangentBasis` and `Ideal.weakRegularFamilyCotangentBasis_apply`, for the basis of the conormal module only.
