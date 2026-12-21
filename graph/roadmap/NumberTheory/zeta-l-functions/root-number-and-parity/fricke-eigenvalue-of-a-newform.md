# Fricke eigenvalue of a newform

Let $N \ge 1$ and let $f \in S_2(\Gamma_0(N))$ be a newform of level $N$: a simultaneous eigenvector of the Hecke
operators in the new subspace $S_2^{\mathrm{new}}(N)$, the orthogonal complement of the oldforms for the Petersson
product, normalised by $a_1(f) = 1$. Then the [Fricke involution](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md)
preserves $S_2^{\mathrm{new}}(N)$ and

$$f \mid_2 W_N = \varepsilon f \qquad \text{for some } \varepsilon = \varepsilon(f) \in \{1, -1\}.$$

Equivalently, the differential $\omega_f = 2\pi i f(z)\,dz$ satisfies $w_N^* \omega_f = \varepsilon \, \omega_f$ for
$w_N(z) = -1/(Nz)$ (a direct computation, worked out here: $f(-1/(Nz)) \, d(-1/(Nz)) = N^{-1} z^{-2} f(-1/(Nz)) \, dz$).

Proof outline. The proof rests on four clauses, each stated by a cited source or a linked page; how they combine
for the $f$ of this page is still to be written (see `## Expansion`).

1. For every prime $p \nmid N$, $(T_p h) \mid_2 W_N = T_p (h \mid_2 W_N)$ for every $h \in S_2(\Gamma_0(N))$
   (`CuspForm.fricke_heckeTLin`). Cremona, §2.4, p. 19: "The product of all the $W_q$ for $q$ dividing $N$ is the
   Fricke involution $W_N$", and "The operators $T_p$ for primes $p$ not dividing $N$ and $W_q$ for primes $q$
   dividing $N$ together generate a commutative $\mathbb{Q}$-algebra".
2. Darmon, (2.12), p. 17, and p. 18: "The involution $w_N$ defined on $S_2^{\mathrm{new}}(N)$ by the rule" (2.12)
   "commutes with the Hecke operators in $\mathbb{T}_0$ and hence preserves the eigenspaces $S_\lambda$". This is the
   preservation of $S_2^{\mathrm{new}}(N)$ by the Fricke involution on the condition that Darmon's operator is
   $h \mapsto -(h \mid_2 W_N)$, which is how the
   [Fricke involution page](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md)
   reads (2.12) once its argument is corrected; the page's statement is not proved unconditionally here.
3. Darmon, Theorem 2.8, p. 17: "Let $f \in S_2^{\mathrm{new}}(N)$ be a simultaneous eigenform for the action of
   $\mathbb{T}_0$. Let $S$ be any finite set of prime numbers and $g \in S_2(N)$ an eigenform for $T_p$ for all
   $p \notin S$. If $a_p(f) = a_p(g)$ for all $p \notin S$, then $g = \lambda f$ for some $\lambda \in \mathbb{C}$."
   (the linked page "[Multiplicity one for weight-two newforms](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/multiplicity-one-for-weight-two-newforms.md)"
   gives $\lambda = a_1(g)$).
4. The [involution property in weight $2$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-fricke-two.md):
   $h \mid_2 W_N \mid_2 W_N = h$ on $S_2(\Gamma_0(N))$ (`CuspForm.fricke_fricke_two`). Darmon, (2.13), p. 18: "for any
   newform $f$ of level $N$, $w_N(f) = \varepsilon f$, where $\varepsilon = \pm 1$".

## Expansion

This node is still to be broken down. Clauses 3 and 4 of the proof outline are the pages under
`## Proof depends on`. A good expansion states and links:

- clause 1, the commutation of $W_N$ with $T_p$ for primes $p \nmid N$ on $S_2(\Gamma_0(N))$, on the page of
  `CuspForm.fricke_heckeTLin`;
- clause 2, the preservation of $S_2^{\mathrm{new}}(N)$ by the Fricke involution, on a page of its own, from Darmon's
  (2.12);
- the derivation of this page's statement for the $f$ of this page from clauses 1 to 4.

## Depends on

- [Petersson pairing of cusp forms for Γ₀(N)](../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/petersson-inner-product/petersson.md), for the Petersson product that defines $S_2^{\mathrm{new}}(N)$
- [Rescaling cusp forms to a higher level](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/oldforms-and-level-raising/rescale-lin.md), for the oldforms
- [The Fricke matrix normalises $\Gamma_0(N)$ and acts on weight-two cusp forms as an involution](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md), for $W_N$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the Hecke operators of which $f$ is an eigenvector

## Proof depends on

- [Multiplicity one for weight-two newforms](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/multiplicity-one-for-weight-two-newforms.md), for clause 3
- [The Fricke map is an involution in weight 2](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-fricke-two.md), for clause 4

Clauses 1 and 2 of the proof outline, and their combination, are proof steps of this page, as the Expansion
describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: §2.3, p. 17 (oldforms, the new subspace, Theorem 2.8 and Corollary 2.9, "The simultaneous
  eigenvector $f_\lambda$ is sometimes called a normalised eigenform or simply a newform of level $N$"); (2.12) and
  (2.13), pp. 17–18 ("The involution $w_N$ defined on $S_2^{\mathrm{new}}(N)$ by the rule" (2.12), p. 17, which
  "commutes with the Hecke operators in $\mathbb{T}_0$", p. 18, and "for any newform $f$ of level $N$,
  $w_N(f) = \varepsilon f$, where $\varepsilon = \pm 1$"). With the
  printed sign of Darmon's operator (2.12), which is $-(f \mid_2 W_N)$ once its argument is corrected (see the
  [Fricke involution page](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md)), $\varepsilon$ would change sign; the
  $\varepsilon$ here is the eigenvalue of $f \mid_2 W_N$, the one for which Darmon's (2.14) holds.
- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online edition,
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed there: §2.4, p. 19
  ("The operators $T_p$ for primes $p$ not dividing $N$ and $W_q$ for primes $q$ dividing $N$ together generate a
  commutative $\mathbb{Q}$-algebra"; the product of the $W_q$ is the Fricke involution $W_N$, with matrix
  $\begin{pmatrix} 0 & -1 \\ N & 0 \end{pmatrix}$).
- W. A. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, American Mathematical
  Society, 2007; author's version, <https://wstein.org/books/modform/stein-modform.pdf>: Theorem 9.4, p. 162 (the
  decomposition of $S_k(\Gamma_1(N))$ into images of new subspaces, each a direct sum of distinct simple modules for
  the Hecke operators $T_n$, $(n, N) = 1$), and the remark after it that the analogue for $\Gamma_0$ is also true.
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: (5.2), p. 243 ("$f \mid w_N = \epsilon \cdot f$").
