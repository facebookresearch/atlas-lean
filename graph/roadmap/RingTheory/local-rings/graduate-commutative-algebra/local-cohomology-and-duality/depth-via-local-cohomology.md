# Depth is the first nonvanishing local cohomology

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module
with $IM \ne M$. Then the following three integers are equal:

1. the $I$-depth of $M$, the length of a maximal $M$-regular sequence in $I$;
2. the least $i$ with $\operatorname{Ext}^i_R(R/I, M) \ne 0$;
3. the least $i$ with $H^i_I(M) \ne 0$.

## Expansion

- Prove that a short exact sequence $0\to N'\to N\to N''\to 0$ of $R$-modules gives a long exact sequence of the groups $\operatorname{Ext}^i_R(M,-)$ (The Stacks project authors, 2026, Tag 00LO, Lemma 10.71.6).
- Prove that $\operatorname{depth}_I(M)=\operatorname{depth}_{I^n}(M)$ for every $n\geq1$ (The Stacks project authors, 2026, Tag 0AVY, proof of Lemma 47.11.1).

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

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.11 (Depth), Lemma 47.11.1, <https://stacks.math.columbia.edu/tag/0AVY>.
