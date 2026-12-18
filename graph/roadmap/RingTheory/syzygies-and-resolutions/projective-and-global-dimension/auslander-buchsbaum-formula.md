# Auslander–Buchsbaum formula

Let $R$ be a Noetherian local ring and $M$ a nonzero finitely generated $R$-module of finite
[projective dimension](projective-dimension.md) $\operatorname{pd}_R M$. Then

$$
\operatorname{pd}_R M + \operatorname{depth} M = \operatorname{depth} R,
$$

where the [depths](../../local-rings/depth-and-regular-sequences/local-depth.md) are taken over $R$.

## Proof sketch

Induct on $\operatorname{depth} M$. If $\operatorname{depth} M = 0$, take a minimal finite free
resolution $0 \to R^{n_e} \to \cdots \to R^{n_0} \to M \to 0$ with $e =
\operatorname{pd}_R M$, whose matrices have entries in $\mathfrak m$. The criterion for exactness
of a complex of free modules gives $\operatorname{depth} R \ge e$, and the depth estimates in the
short exact sequences cut out of the resolution give $0 = \operatorname{depth} M \ge
\operatorname{depth} R - e$. If $\operatorname{depth} M > 0$, choose $x \in \mathfrak m$ that is
a nonzerodivisor on both $M$ and $R$. Reducing a minimal resolution of $M$ modulo $x$ gives a
minimal resolution of $M/xM$ over $R/xR$, so $\operatorname{pd}_{R/xR}(M/xM) =
\operatorname{pd}_R M$, while $\operatorname{depth}(R/xR) = \operatorname{depth} R - 1$ and
$\operatorname{depth}(M/xM) = \operatorname{depth} M - 1$; the formula for $M/xM$ over $R/xR$
follows by induction and gives the formula for $M$.

## Expansion

- Prove that when $\operatorname{depth} M > 0$ and $M$ has finite projective dimension, $\operatorname{depth} R > 0$ (stated without proof in The Stacks project authors, 2026, Tag 090V, Proposition 10.111.1, proof).
- Prove that when $\operatorname{depth} R > 0$ and $\operatorname{depth} M > 0$ there is $x$ in the [maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m$ that is a nonzerodivisor on both $R$ and $M$ (The Stacks project authors, 2026, Tag 090V, Proposition 10.111.1, proof).
- Prove that for such $x$, reducing a minimal finite free resolution of $M$ modulo $x$ gives a minimal finite free resolution of $M/xM$ over $R/xR$ (stated without proof in The Stacks project authors, 2026, Tag 090V, Proposition 10.111.1, proof).
- Prove that for such $x$, the depth of $M/xM$ over $R$ equals its depth over $R/xR$ (stated without proof in The Stacks project authors, 2026, Tag 090V, Proposition 10.111.1, proof).
- Prove that for such $x$, the depth of $R/xR$ over $R$ equals its depth over $R/xR$ (stated without proof in The Stacks project authors, 2026, Tag 090V, Proposition 10.111.1, proof).

## Depends on

- [Projective dimension of an object](projective-dimension.md)
- [Depth of a module over a local ring](../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Depth is the length of a maximal regular sequence](../../local-rings/depth-and-regular-sequences/depth-via-regular-sequences.md)
- [Nakayama's lemma for finitely generated submodules](../../local-rings/nakayama-lemma.md)
- [Splitting off a trivial summand](splitting-trivial-summand.md)
- [Exactness criterion for complexes of finite free modules](exactness-criterion-finite-free-complex.md)
- [Depth inequalities in a short exact sequence](depth-in-short-exact-sequence.md)
- [Depth drops by one modulo a nonzerodivisor](../../local-rings/depth-and-regular-sequences/depth-quot-smul-top.md)
- [Depth drops by one modulo a nonzerodivisor](../../local-rings/depth-and-regular-sequences/depth-quot-smul-top-add-one.md)
- [Maximal ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.111 (Auslander-Buchsbaum), Proposition 10.111.1, <https://stacks.math.columbia.edu/tag/090U>.
