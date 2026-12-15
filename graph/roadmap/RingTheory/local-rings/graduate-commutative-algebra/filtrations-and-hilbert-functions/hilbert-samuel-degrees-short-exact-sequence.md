# Degrees of Hilbert–Samuel polynomials in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an ideal of definition. Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of [finite $R$-modules](../../../modules/finitely-generated-module.md). Then the following hold for the
[Hilbert–Samuel functions](hilbert-samuel-function.md) and their
eventual polynomials and degrees:

1. If $M'$ does not have [finite length](module-length.md), then
   $\chi_{I,M}-\chi_{I,M''}-\chi_{I,M'}$ agrees for all sufficiently large $n$ with a
   numerical polynomial of degree strictly less than $\deg(\chi_{I,M'})$.
2. $\max\{\deg(\chi_{I,M'}),\deg(\chi_{I,M''})\}=\deg(\chi_{I,M})$.
3. $\max\{d(M'),d(M'')\}=d(M)$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [Length of a module](module-length.md)

## Proof depends on

- [Hilbert–Samuel functions in a short exact sequence](hilbert-samuel-functions-short-exact-sequence.md)
- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md)
- [The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Expansion

- Define an ideal of definition of a Noetherian local ring (The Stacks Project, Section 10.59).
- Define numerical polynomials (The Stacks Project, Section 10.58).
- Define the degree $\deg(\chi_{I,M})$ of the polynomial with which $\chi_{I,M}$ eventually agrees (The Stacks Project, Section 10.59).
- Define $d(M)$ for a finite $R$-module $M$ (The Stacks Project, Section 10.59).
- Prove that if a finite $R$-module $M$ does not have finite length and $M' \subset M$ is a
  [submodule](../../../../Algebra/modules/submodule.md) of finite colength, then $\chi_{I,M} - \chi_{I,M'}$ is a polynomial of degree less
  than the degree of either (The Stacks Project, Lemma 10.59.9, tag 00KB).
- Prove that $\max\{d(M'),d(M'')\}=d(M)$ when one of $M$, $M'$, $M''$ is zero (not covered in
  The Stacks Project, Lemma 10.59.10, tag 00KC).
- Prove that if $f$ is a numerical polynomial of degree $e > 0$ and $c$ is an integer, then
  $n \mapsto f(n) - f(n - c)$ is a numerical polynomial of degree less than $e$ (used without proof in
  The Stacks Project, Lemma 10.59.10, tag 00KC).
- Prove that the polynomial with which a Hilbert–Samuel function eventually agrees has a
  nonnegative leading coefficient (used without proof in The Stacks Project, Lemma 10.59.10,
  tag 00KC).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59,
  Lemma 10.59.10 and its proof, tag 00KC, <https://stacks.math.columbia.edu/tag/00KC>.
