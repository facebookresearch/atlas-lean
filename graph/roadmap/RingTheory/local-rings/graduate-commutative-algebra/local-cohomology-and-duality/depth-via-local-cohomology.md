# Depth is the first nonvanishing local cohomology

Let $R$ be a Noetherian ring, $I \subseteq R$ an ideal and $M$ a finitely generated $R$-module
with $IM \ne M$. Then the following three integers are equal:

1. the $I$-depth of $M$, the length of a maximal $M$-regular sequence in $I$;
2. the least $i$ with $\operatorname{Ext}^i_R(R/I, M) \ne 0$;
3. the least $i$ with $H^i_I(M) \ne 0$.

## Expansion

Proof inputs:
- Prove $\operatorname{depth}_I(M)=\operatorname{depth}_{I^n}(M)$ for every integer $n \geq 1$ under the hypotheses above.
- Prove that $\operatorname{depth}_I(M)$ is finite and, when it is positive, that some nonzerodivisor $f \in I$ on $M$ has $\operatorname{depth}_I(M/fM)=\operatorname{depth}_I(M)-1$ (used in the induction in Stacks Lemma 47.11.1).
- Prove the long exact sequence of $\operatorname{Ext}$ groups for a short exact sequence of modules.
- Prove that $\operatorname{Ext}^i_R(N,M)=0$ for $i<\operatorname{depth}_I(M)$ when $N$ is a finitely generated $R$-module annihilated by a power of $I$ (Stacks Lemma 47.11.1).
- Prove that $H^i_I(M)$ is the colimit of $\operatorname{Ext}^i_R(R/I^n, M)$ and that the map $\operatorname{Ext}^{d}_R(R/I,M)\to H^{d}_I(M)$ is injective for $d=\operatorname{depth}_I(M)$ (Stacks Lemma 47.11.1).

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
