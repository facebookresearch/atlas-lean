# Serre's homological characterization of regular local rings

Let $(R, \mathfrak m, \kappa)$ be a Noetherian local ring. The following are equivalent:

1. the residue field $\kappa$ has finite [projective dimension](projective-dimension.md) as an
   $R$-module;
2. $R$ has finite [global dimension](global-dimension.md);
3. $R$ is a [regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md).

When they hold, the global dimension of $R$ equals $\dim R = \dim_\kappa \mathfrak m/\mathfrak m^2$.

## Proof sketch

(2) implies (1) at once. From (1), the projective dimension of $\kappa$ is at least
$\dim_\kappa \mathfrak m/\mathfrak m^2$ and at most $\dim R$, which forces regularity. Conversely,
over a regular local ring $R$ of dimension $d$ the residue field is the quotient by a regular
system of parameters, a regular sequence of length $d$, so it has projective dimension $d$; more
generally every finitely generated module of depth $e$ has a finite free resolution of length
$d - e$, because $R$ is Cohen–Macaulay and its maximal Cohen–Macaulay modules are free. Since the
global dimension is computed on cyclic modules, it is at most $d$.

## Depends on

- [Global dimension of a ring](global-dimension.md)
- [Regular local ring](../../local-rings/regular-local-rings/regular-local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Projective dimension of the quotient by a regular sequence](projective-dimension-regular-quotient.md)
- [Every regular local ring is Cohen-Macaulay](../../local-rings/regular-local-rings/regular-local-cohen-macaulay.md)
- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../local-rings/depth-and-regular-sequences/depth-at-most-dimension.md)
- [Lower bound on the projective dimension of the residue field](projective-dimension-residue-field-lower-bound.md)
- [Finite projective dimension of the residue field is at most the dimension](projective-dimension-residue-field-le-dimension.md)
- [Finite free resolutions over a regular local ring](regular-local-finite-free-resolution.md)
- [Dimension theorem for Noetherian local rings](../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)
- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Proposition 10.110.1,
  Lemmas 10.110.3 and 10.110.4 and Proposition 10.110.5, <https://stacks.math.columbia.edu/tag/065U>.
