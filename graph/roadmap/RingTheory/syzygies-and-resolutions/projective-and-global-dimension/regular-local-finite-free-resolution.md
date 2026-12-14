# Finite free resolutions over a regular local ring

Let $R$ be a [regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md) of dimension $d$. Every finite $R$-module $M$ of depth $e$, with $e \leq d$, has a finite free resolution

$$0 \to F_{d-e} \to \ldots \to F_0 \to M \to 0$$

with each $F_i$ finite free. In particular $R$ has [global dimension](global-dimension.md) at most $d$.

## Expansion

- Expand the proof of Stacks Proposition 10.110.1 (tag 00O7), which uses Stacks Lemma 10.106.6 (tag 00NT) that maximal Cohen–Macaulay modules over a regular local ring are free, Stacks Lemma 10.104.9 (tag 00NG) giving a maximal Cohen–Macaulay syzygy after $d - e$ steps, and Stacks Lemma `lemma-finite-gl-dim` for the global dimension bound.

## Depends on

- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Global dimension of a ring](global-dimension.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Proposition 10.110.1, <https://stacks.math.columbia.edu/tag/00O7>.
