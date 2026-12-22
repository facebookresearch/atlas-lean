# Degrees of Hilbert–Samuel polynomials in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an [ideal of definition](hilbert-samuel-function.md). Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of [finite $R$-modules](../../../modules/finitely-generated-module.md). Here a *numerical polynomial* is a
function $f$ defined for all sufficiently large integers $n$ for which there are $r \ge 0$ and integers
$a_0, \ldots, a_r$ with $f(n) = \sum_{i=0}^r \binom{n}{i} a_i$ for all sufficiently large $n$. For a finite
$R$-module $N$, $\deg(\chi_{I,N})$ is the degree of the polynomial with which the
[Hilbert–Samuel function](hilbert-samuel-function.md) $\chi_{I,N}$ agrees for all sufficiently large $n$,
and $d(N)$ is $-\infty$ if $N = 0$ and $\deg(\chi_{\mathfrak m,N})$ otherwise, where $\mathfrak m$ is the
maximal ideal of $R$. Then:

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
- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../adic-and-derived-completion/artin-rees-lemma.md)
- [The Hilbert–Samuel function is eventually polynomial](hilbert-samuel-polynomial.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Expansion

- Prove that if a finite $R$-module $M$ does not have finite length and $M' \subset M$ is a
  [submodule](../../../../Algebra/modules/submodule.md) of finite colength, then $\chi_{I,M} - \chi_{I,M'}$ is a polynomial of degree less
  than the degree of either (The Stacks Project, Lemma 10.59.9, tag 00KB).
- Prove that $\max\{d(M'),d(M'')\}=d(M)$ when one of $M$, $M'$, $M''$ is zero (stated without proof in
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
- The Stacks Project, Section 10.58, Definition 10.58.3 (numerical polynomials), tag 00JX,
  <https://stacks.math.columbia.edu/tag/00JX>, and Section 10.59, Definition 10.59.8 ($d(M)$),
  <https://stacks.math.columbia.edu/tag/00K4>.
