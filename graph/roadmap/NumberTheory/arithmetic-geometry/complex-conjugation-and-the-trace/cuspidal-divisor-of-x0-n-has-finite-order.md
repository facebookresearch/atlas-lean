# The cuspidal divisor $(0) - (\infty)$ has finite order

Let $N \ge 1$ and let $J_0(N)$ be the Jacobian of the
[modular curve](../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md) $X_0(N)$ over
$\mathbb{Q}$, with its cusps $0$ and $\infty$, both rational over $\mathbb{Q}$. Then the divisor class of $(0) - (\infty)$
is a point of finite order of $J_0(N)(\mathbb{Q})$. Moreover the Fricke involution $w_N$ sends the cusp $\infty$ to
the cusp $0$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the finite order of the class of the rational divisor $(0) - (\infty)$, through the Hecke operators $T_p$,
  $p \nmid N$, which fix each of the two rational cusps with multiplicity $p + 1$, so act on that class by $p + 1$ (the
  theorem of Manin and Drinfeld covers every cuspidal divisor class of degree zero, but at nonsquarefree level not all
  cusps are rational, and for those the same argument needs $p \equiv 1 \pmod N$);
- the step of Manin and Drinfeld that turns this into finite order: for $p \nmid N$, the endomorphism $T_p - (p + 1)$ of
  $J_0(N)$ is an isogeny, that is, has finite kernel, which then contains the class of $(0) - (\infty)$. Its action on the
  cotangent space of $J_0(N)$ at the origin, the space $S_2(\Gamma_0(N))$ of differentials $f(z)\,dz$, has the
  eigenvalues $\lambda - (p + 1)$ for the eigenvalues $\lambda$ of $T_p$, which are nonzero as
  $\lvert \lambda \rvert \le 2\sqrt{p} < p + 1$ by the [Ramanujan bound](../../modular-forms-q-series/modular-forms/hecke-eigenvalues-of-weight-two-normalized-eigen/ramanujan-bound-for-weight-two-hecke-eigenvalues.md)
  (Eichler–Shimura with the Hasse–Weil bound); an endomorphism of an abelian variety that is invertible on the
  tangent space has finite kernel (worked out here; Darmon uses $T_p - (p + 1)$ in this way in the proof of Theorem 2.20,
  p. 24, citing Manin);
- the action of $w_N$ on the cusps, from $w_N(z) = -1/(Nz)$ on $\mathfrak{H}^*$.

## Depends on

- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/modular-curve-of-a-group-of-level-n.md), for $X_0(N)$ and its Jacobian

## Proof depends on

- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for the Hecke operators on $J_0(N)$
- [Ramanujan bound for the Hecke eigenvalues of weight two](../../modular-forms-q-series/modular-forms/hecke-eigenvalues-of-weight-two-normalized-eigen/ramanujan-bound-for-weight-two-hecke-eigenvalues.md), for $\lvert \lambda \rvert \le 2\sqrt{p} < p + 1$, so that $T_p - (p + 1)$ is an isogeny of $J_0(N)$

The rest of its proof is that of the sources below, as the Expansion describes.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320: Chapter I, §9, p. 232 ("since the cuspidal divisor $(0)-(\infty)$ has finite order in $J(\mathbb{Q})$"); §2,
  p. 227 ("This involution interchanges the cusps $\infty$ and $0$.").
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: proof of Proposition 5.3, p. 243 ("Since $w_N\infty$ is the cusp $0$ of $X_0(N)$, and the class of
  $(0 - \infty)$ is torsion in the Jacobian").
- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: Theorem 2.20 and its proof, p. 24 ("a consequence of a more general result of Manin and
  Drinfeld, cf. [Man72]"; "for all $p \equiv 1 \pmod N$, the expression $(T_p - (p + 1))\lambda_E\{x \to y\}$ can be
  written as a sum of expressions of the form $\lambda_E\{x_j \to y_j\}$, where $x_j$ and $y_j$ belong to the same
  $\Gamma_0(N)$-orbit"), the same use of $T_p - (p + 1)$ on modular symbols.
- Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR Ser. Mat. 36 (1972),
  19–66, the theorem of Manin and Drinfeld; not read here, cited as Darmon (p. 24) cites it.
