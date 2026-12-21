# Hilbert–Samuel function of a module over a Noetherian local ring

Let $(R, \mathfrak m)$ be a Noetherian local ring. An *ideal of definition* of $R$ is an ideal
$I$ with $\sqrt I = \mathfrak m$; then $\mathfrak m^r \subseteq I$ for some $r$. For a finitely
generated $R$-module $M$, every $M/I^{n+1}M$ has finite [length](module-length.md), and the
*Hilbert–Samuel function* of $M$ with respect to $I$ is

$$
\chi_{I,M}(n) = \ell_R\big(M / I^{n+1} M\big), \qquad n \ge 0.
$$

The associated *Hilbert function* is $\varphi_{I,M}(n) = \ell_R(I^n M / I^{n+1} M)$, so that
$\chi_{I,M}(n) = \sum_{i=0}^n \varphi_{I,M}(i)$. For $I = \mathfrak m$ one writes $\chi_M$
and $\varphi_M$.

The shift $n + 1$ follows the cited source; other texts use $\ell_R(M/I^nM)$, which changes the
function by a translation and leaves its degree unchanged.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Length of a module](module-length.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Radical of an ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59 (Noetherian local rings), Definition 10.59.1 and the text after it,
  <https://stacks.math.columbia.edu/tag/00K4>.
