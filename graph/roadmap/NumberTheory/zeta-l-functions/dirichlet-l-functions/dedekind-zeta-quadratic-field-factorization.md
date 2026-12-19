# Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$

Let $K$ be a quadratic field, a number field of degree $2$ over $\mathbb{Q}$, of discriminant $D$, let $\zeta_K(s) = \sum_{\mathfrak{a}} N(\mathfrak{a})^{-s}$ be its
Dedekind zeta function, the sum running over the nonzero ideals $\mathfrak{a}$ of the ring of integers
$\mathcal{O}_K$ and $N(\mathfrak{a}) = \#(\mathcal{O}_K / \mathfrak{a})$ being the [absolute norm](../../../RingTheory/dedekind-domains/ideal-absolute-norm.md), and let $\left(\frac{D}{n}\right)$ be the [Kronecker symbol](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md). Then

$$\zeta_K(s) = \zeta(s) \, L(s, \chi_D) \qquad (\operatorname{Re} s > 1),$$

where $\zeta$ is the Riemann zeta function and $L(s, \chi_D) = \sum_{n \ge 1} \left(\frac{D}{n}\right) n^{-s}$.

## Related topics

- [Quadratic Dirichlet character of a fundamental discriminant](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md): for a fundamental discriminant $D$ there is a unique integer-valued Dirichlet character $\chi$ modulo $|D|$ with $\chi(n \bmod |D|) = \left(\frac{D}{n}\right)$ for every natural number $n$.

## Sources

- C. L. Siegel, *Lectures on advanced analytic number theory*, notes by S. Raghavan, Tata Institute of
  Fundamental Research Lectures on Mathematics 23, Bombay (1961, reissued 1965),
  <https://www.math.tifr.res.in/~publ/ln/tifr23.pdf> (copy:
  <https://www-users.cse.umn.edu/~garrett/m/mfms/notes_2013-14/Siegel_AdvAnNoTh.pdf>), Chapter 2, §1,
  p. 67: "the trivial decomposition $\zeta_d(s) = \zeta(s) L_d(s)$", with $L_d(s) = \sum_n \left(\frac{d}{n}\right) n^{-s}$; equation (63) of Chapter 2, §1.
- M. Kirschmer, *Definite quadratic and hermitian forms with small class number*, Habilitationsschrift,
  RWTH Aachen University (2016), <http://www.math.rwth-aachen.de/~Markus.Kirschmer/papers/herm.pdf>,
  Section 4.1: Theorem 4.1.2 (Euler product of $\zeta_F$) and equation (4.1.1), $L_K(\chi, s) = \zeta_F(s) / \zeta_K(s)$
  for $\operatorname{Re} s > 1$, for a quadratic extension $F$ of a totally real field $K$ and the nontrivial character
  $\chi$ of $\mathrm{Gal}(F/K)$, with the associated function on prime ideals of $K$ equal to $0$, $-1$, $1$ at the
  primes that ramify, are inert and split in $F$; here $K = \mathbb{Q}$.
- D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*,
  Universitext, Springer (2008), 1–103,
  <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf>, §6.3, p. 84:
  the multiplicative decomposition $\zeta_K(s) = \zeta(s) L(s, \chi_D)$, for an imaginary quadratic field $K$ (the setting of the
  theorem it comes with, "Let $K$ be an imaginary quadratic field of discriminant $D$").
