# Degrees of Hilbert–Samuel polynomials in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an [ideal of definition](hilbert-samuel-function.md). Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of [finite $R$-modules](../../../modules/finitely-generated-module.md). Then the following hold for the
[Hilbert–Samuel functions](hilbert-samuel-function.md) and their
[eventual polynomials and degrees](hilbert-samuel-polynomial.md):

1. If $M'$ does not have [finite length](module-length.md), then
   $\chi_{I,M}-\chi_{I,M''}-\chi_{I,M'}$ agrees for all sufficiently large $n$ with a
   [numerical polynomial](hilbert-samuel-polynomial.md) of degree strictly less than $\deg(\chi_{I,M'})$.
2. $\max\{\deg(\chi_{I,M'}),\deg(\chi_{I,M''})\}=\deg(\chi_{I,M})$.
3. $\max\{d(M'),d(M'')\}=d(M)$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)
- [Length of a module](module-length.md)

## Proof depends on

- [Hilbert–Samuel functions in a short exact sequence](hilbert-samuel-functions-short-exact-sequence.md)
- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md)

## Expansion

- Prove that if a finite $R$-module $M$ does not have finite length and $M' \subset M$ is a
  submodule of finite colength, then $\chi_{I,M} - \chi_{I,M'}$ is a polynomial of degree less
  than the degree of either (The Stacks Project, Lemma 10.59.9, tag 00KB, with Lemma 10.59.2
  that its proof uses).
- Prove assertion 3 in the cases where one of $M$, $M'$ or $M''$ is zero, which the proof of
  The Stacks Project, Lemma 10.59.10, tag 00KC, omits.
- Prove that if $f$ is a numerical polynomial of degree $e > 0$ and $c$ is an integer, then
  $n \mapsto f(n) - f(n - c)$ is a numerical polynomial of degree less than $e$, which the proof
  of The Stacks Project, Lemma 10.59.10, tag 00KC, asserts by elementary calculus.
- Prove that the polynomial with which a Hilbert–Samuel function eventually agrees has a
  nonnegative leading coefficient, which the proof of The Stacks Project, Lemma 10.59.10,
  tag 00KC, asserts.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59,
  Lemma 10.59.10 and its proof, tag 00KC, <https://stacks.math.columbia.edu/tag/00KC>.
