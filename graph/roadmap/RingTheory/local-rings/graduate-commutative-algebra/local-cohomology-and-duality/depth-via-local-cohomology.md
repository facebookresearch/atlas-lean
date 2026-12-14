# Depth is the first nonvanishing local cohomology

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module
with $IM \ne M$. Then the following three integers are equal:

1. the $I$-depth of $M$, the length of a maximal $M$-regular sequence in $I$;
2. the least $i$ with $\operatorname{Ext}^i_R(R/I, M) \ne 0$;
3. the least $i$ with $H^i_I(M) \ne 0$.

## Expansion

Prove $\operatorname{depth}_I(M)=\operatorname{depth}_{I^n}(M)$ for every
integer $n \geq 1$ under the hypotheses above.
[Powers of regular sequences](powers-of-regular-sequences.md) states the
equivalence for powers of the elements of a regular sequence; the equality
of these ideal-depths requires a separate argument.

Establish the finiteness of ideal-depth and the choice of a nonzerodivisor
$f \in I$ with
$\operatorname{depth}_I(M/fM)=\operatorname{depth}_I(M)-1$
when $\operatorname{depth}_I(M)>0$, as used in the induction in Lemma 47.11.1.
Establish the long exact sequence of Ext groups used there.

Prove the vanishing of $\operatorname{Ext}^i_R(N,M)$ for
$i<\operatorname{depth}_I(M)$ when $N$ is a finite $R$-module annihilated by a
power of $I$, as asserted in Lemma 47.11.1. Establish the colimit description
of local cohomology and the injectivity of the map used in that proof:

$$
\operatorname{Ext}^{\operatorname{depth}_I(M)}_R(R/I,M)
\longrightarrow H^{\operatorname{depth}_I(M)}_I(M).
$$

## Depends on

- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Local cohomology of a module](local-cohomology.md)
- [Depth of a module with respect to an ideal](../../depth-and-regular-sequences/ideal-depth.md)
- [Regular sequence on a module](../../regular-sequence.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Ext groups of modules](ext-groups-of-modules.md)

## Proof depends on

- [Depth is the length of a maximal regular sequence](../../depth-and-regular-sequences/depth-via-regular-sequences.md)
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../../../noetherian-and-artinian-rings/associated-primes-of-modules/zero-divisors-associated-primes.md)
- [Powers of regular sequences](powers-of-regular-sequences.md)
- [Prime avoidance](../../../commutative-rings/prime-ideals-and-radicals/prime-avoidance.md)
- [Annihilation of Ext groups](annihilation-of-ext-groups.md)
- [Finiteness of Ext groups](finiteness-of-ext-groups.md)
- Finiteness of ideal-depth and reduction by a nonzerodivisor, used in Section 47.11, proof of Lemma 47.11.1.
- Long exact sequences of Ext groups, used in Section 47.11, proof of Lemma 47.11.1.
- Vanishing of Ext below ideal-depth for finite modules annihilated by a power of the ideal, asserted in Lemma 47.11.1.
- The colimit description of local cohomology, cited in Section 47.11, proof of Lemma 47.11.1.
- Injectivity of the map from Ext to local cohomology in the depth degree, used in Section 47.11, proof of Lemma 47.11.1.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.11 (Depth), Lemma 47.11.1, <https://stacks.math.columbia.edu/tag/0AVY>.
