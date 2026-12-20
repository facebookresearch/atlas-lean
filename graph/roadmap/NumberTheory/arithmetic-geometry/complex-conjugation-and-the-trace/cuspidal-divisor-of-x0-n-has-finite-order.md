# The cuspidal divisor $(0) - (\infty)$ has finite order

Let $N \ge 1$ and let $J_0(N)$ be the Jacobian of the
[modular curve](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md) $X_0(N)$ over
$\mathbb{Q}$, with its cusps $0$ and $\infty$, both rational over $\mathbb{Q}$. Then the divisor class of $(0) - (\infty)$
is a point of finite order of $J_0(N)(\mathbb{Q})$. Moreover the Fricke involution $w_N$ sends the cusp $\infty$ to
the cusp $0$.

The finite order follows from [the Manin–Drinfeld theorem for $X_0(N)$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/manin-drinfeld-theorem-for-x0-n.md):
Cremona describes $J_0(N)(\mathbb{C})$ as $\mathbb{C}^g$ modulo the lattice of periods of a basis of $S_2(\Gamma_0(N))$
over the integral homology, and the Manin–Drinfeld theorem puts the symbol $\{0, \infty\}$ in the rational homology,
so that a multiple of it is a period. Under the
[Abel–Jacobi map on divisors](../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/abel-jacobi-div.md),
the divisor $(0) - (\infty)$ goes to the vector of integrals of that basis from $\infty$ to $0$, the periods of
$\{\infty, 0\}$. The Fricke involution comes from $z \mapsto -1/(Nz)$, which sends $\infty$ to $0$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for $X_0(N)$ and its Jacobian

## Proof depends on

- [The Manin–Drinfeld theorem for $X_0(N)$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/manin-drinfeld-theorem-for-x0-n.md), for $\{0, \infty\}$ in the rational homology
- [Modular symbols on $X_0(N)$](../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/modular-symbols-on-x0-n.md), for the symbol $\{\infty, 0\}$ and its periods
- [Abel-Jacobi map on divisors](../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/abel-jacobi-div.md), for the image of $(0) - (\infty)$ as a vector of integrals modulo periods
- [Abel-Jacobi map modulo periods](../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/complex-line-integrals-and-abel-jacobi-vectors/abel-jacobi-div-sub-mem-period-subgroup.md), for its independence of the paths
- [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/cusp-forms-as-one-forms-on-the-modular-jacobian.md), for $S_2(\Gamma_0(N))$ as the space of holomorphic $1$-forms on $J_0(N)$
- [Coe fricke GL smul](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/coe-fricke-gl-smul.md), for $w_N$ acting by $z \mapsto -1/(Nz)$

The rest of its proof is that of the sources below.

## Remarks

- the finite order of the class of the rational divisor $(0) - (\infty)$, through the Hecke operators $T_p$,
  $p \nmid N$, which fix each of the two rational cusps with multiplicity $p + 1$, so act on that class by $p + 1$ (the
  theorem of Manin and Drinfeld covers every cuspidal divisor class of degree zero, but at nonsquarefree level not all
  cusps are rational, and for those the same argument needs $p \equiv 1 \pmod N$);
- the step of Manin and Drinfeld that turns this into finite order: for $p \nmid N$, the endomorphism $T_p - (p + 1)$ of
  $J_0(N)$ is an isogeny, that is, has finite kernel, which then contains the class of $(0) - (\infty)$. Its action on the
  cotangent space of $J_0(N)$ at the origin, the space $S_2(\Gamma_0(N))$ of differentials $f(z)\,dz$, has the
  eigenvalues $\lambda - (p + 1)$ for the eigenvalues $\lambda$ of $T_p$, which are nonzero as
  $\lvert \lambda \rvert \le 2\sqrt{p} < p + 1$ by the [Ramanujan bound](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-eigenvalues-of-weight-two-normalized-eigen/ramanujan-bound-for-weight-two-hecke-eigenvalues.md)
  (Eichler–Shimura with the Hasse–Weil bound); an endomorphism of an abelian variety that is invertible on the
  tangent space has finite kernel (worked out here; Darmon uses $T_p - (p + 1)$ in this way in the proof of Theorem 2.20,
  p. 24, citing Manin);

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press, 1997; online
  edition (the second edition with its errata corrected),
  <https://johncremona.github.io/book/fulltext/chapter2.pdf>, cited by the page numbers printed in it:
  Chapter II, §2.1.2, p. 10, the Jacobian of $X_G$ as $\mathbb{C}^g$ modulo the lattice spanned by the periods of a basis
  of $S_2(G)$ over the integral homology; §2.1.5, Theorem 2.1.3, p. 13, the rationality of $\{0, \infty\}$; §2.4, p. 19,
  the Fricke involution $W_N$ as the transformation $z \mapsto -1/(Nz)$.
- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320:
  Chapter I, §9, p. 232, which uses the finite order of the class of the cuspidal divisor $(0) - (\infty)$ in $J(\mathbb{Q})$;
  §2, p. 227, where the involution $w_N$ is said to interchange the cusps $\infty$ and $0$.
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: proof of Proposition 5.3, p. 243, which
  uses that $w_N \infty$ is the cusp $0$ and that the class of $(0) - (\infty)$ is torsion in the Jacobian.
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: §2.7, Theorem 2.20 and its proof, p. 24, a statement on modular symbols that Darmon presents
  as a consequence of a theorem of Manin and Drinfeld, proved with $T_p - (p + 1)$ for $p \equiv 1 \pmod N$.
- Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR Ser. Mat. 36 (1972),
  19–66, the theorem of Manin and Drinfeld; not read here, cited as Darmon (p. 24) cites it.
