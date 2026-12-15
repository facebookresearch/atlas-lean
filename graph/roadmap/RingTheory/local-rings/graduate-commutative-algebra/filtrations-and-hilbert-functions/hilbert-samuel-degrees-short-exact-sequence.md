# Degrees of Hilbert–Samuel polynomials in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an [ideal of definition](hilbert-samuel-function.md). Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of finite $R$-modules. Then the following hold for the
[Hilbert–Samuel functions](hilbert-samuel-function.md) and their
[eventual polynomials and degrees](hilbert-samuel-polynomial.md):

1. If $M'$ does not have [finite length](module-length.md), then
   $\chi_{I,M}-\chi_{I,M''}-\chi_{I,M'}$ agrees for all sufficiently large $n$ with a
   numerical polynomial of degree strictly less than $\deg(\chi_{I,M'})$.
2. $\max\{\deg(\chi_{I,M'}),\deg(\chi_{I,M''})\}=\deg(\chi_{I,M})$.
3. $\max\{d(M'),d(M'')\}=d(M)$.

## Expansion

- Supply the finite-colength comparison of Hilbert–Samuel polynomials
  (The Stacks Project, Lemma 10.59.9, tag 00KB), including Lemma 10.59.2 used in its proof.
- Supply the cases of assertion 3 in which at least one of $M$, $M'$ or $M''$ is zero,
  omitted in the proof of The Stacks Project, Lemma 10.59.10, tag 00KC.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)
- [Length of a module](module-length.md)

## Proof depends on

- [Hilbert–Samuel functions in a short exact sequence](hilbert-samuel-functions-short-exact-sequence.md)
- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md)
- The finite-colength comparison of Hilbert–Samuel polynomials
  (The Stacks Project, Lemma 10.59.9, tag 00KB).
- The degree drop under translation of a polynomial, and the nonnegativity of leading
  coefficients, used in the proof of The Stacks Project, Lemma 10.59.10, tag 00KC.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59,
  Lemma 10.59.10 and its proof, tag 00KC, <https://stacks.math.columbia.edu/tag/00KC>.
