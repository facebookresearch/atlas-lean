# Finite free resolutions over a regular local ring

Suppose $R$ is a [regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md) whose [Krull dimension](../../local-rings/krull-dimension/krull-dimension.md) is $d$, and let $M$ be a nonzero [finitely generated](../../modules/finitely-generated-module.md) $R$-module whose [depth](../../local-rings/depth-and-regular-sequences/local-depth.md) is $e$. Then there is an exact sequence

$$0 \to F_{d-e} \to \ldots \to F_0 \to M \to 0$$

in which every $F_i$ is a finitely generated [free](../../../LinearAlgebra/bases-and-dimension/free-module.md) $R$-module. As a consequence, $R$ has [global dimension](global-dimension.md) bounded above by $d$.

## Depends on

- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Global dimension of a ring](global-dimension.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Depth of a module over a local ring](../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Every regular local ring is Cohen-Macaulay](../../local-rings/regular-local-rings/regular-local-cohen-macaulay.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Cohen–Macaulay module over a Noetherian local ring](../../local-rings/depth-and-regular-sequences/cohen-macaulay-module.md)
- [Cohen–Macaulay local ring](../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md)

## Expansion

- Prove that a maximal [Cohen–Macaulay module](../../local-rings/depth-and-regular-sequences/cohen-macaulay-module.md) over a regular local ring is free (The Stacks project authors, 2026, Tag 00NT, Lemma 10.106.6).
- Prove that a finite module of depth $e$ over a [Noetherian](../../noetherian-and-artinian-rings/noetherian-ring.md) local [Cohen–Macaulay ring](../../local-rings/depth-and-regular-sequences/cohen-macaulay-local-ring.md) of dimension $d$ has a maximal Cohen–Macaulay syzygy after $d - e$ steps (The Stacks project authors, 2026, Tag 00NG, Lemma 10.104.9).
- Prove that a Noetherian ring has global dimension at most $d$ if every finite module has a finite free resolution of length at most $d$ (The Stacks project authors, 2026, Tag 065T, Lemma 10.109.12).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Proposition 10.110.1, <https://stacks.math.columbia.edu/tag/00O7>.
