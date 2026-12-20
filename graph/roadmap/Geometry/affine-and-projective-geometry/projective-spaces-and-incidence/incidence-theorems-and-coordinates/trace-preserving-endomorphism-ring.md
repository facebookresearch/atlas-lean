# The ring of trace-preserving endomorphisms

Let $T$ be the translation group of an affine plane satisfying $K_1$ (translations act transitively). Write $e$ for the identity translation. An endomorphism $a:T\to T$ is **trace-preserving** if

$$
t(a(u))\subseteq t(u)\qquad(u\in T),
$$

where $t(u)$ uses only points moved by $u$, so $t(e)=\varnothing$.

The set $D$ of these endomorphisms is closed under the operations

$$
(a+b)(u)=a(u)b(u),\qquad (ab)(u)=a(b(u)),
$$

where the product on the right of the addition formula is composition of translations. With these operations $D$ is a ring with zero $u\mapsto e$ and identity $u\mapsto u$, distinct from zero.

## Depends on

- [Translations form a normal subgroup of the dilatations](normal-subgroup-of-translations.md)
- [Affine translations and fixed points](affine-translations-and-fixed-points.md)
- [Parallel Desargues and the existence of translations](parallel-desargues-and-translations.md)

## Proof depends on

- [The abelian, simply transitive translation group](simply-transitive-translation-group.md)
- [The direction of a translation](direction-of-a-translation.md)

## Sources

- Mark Mandelkern, [*Constructive Coordinatization of Desarguesian Planes*](https://arxiv.org/pdf/2402.07382v1), Beiträge zur Algebra und Geometrie 48 (2007), 547–589, arXiv:2402.07382v1, §3, Definition 3.11, p. 16; §5, Definitions 5.2 and 5.4, examples following Definition 5.2, footnote 28 and Theorem 5.5, pp. 22–23.
