# Ramanujan bound for the Hecke eigenvalues of weight two

Let $N \ge 1$ and let $p$ be a prime not dividing $N$. Then every eigenvalue $\lambda$ of the
[Hecke operator $T_p$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md) on the space
$S_2(\Gamma_0(N))$ of [cusp forms](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for
[$\Gamma_0(N)$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) satisfies

$$\lvert \lambda \rvert \le 2\sqrt{p}.$$

In particular $\lambda \ne p + 1$, since $p + 1 - 2\sqrt{p} = (\sqrt{p} - 1)^2 > 0$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the Eichler–Shimura congruence relation: $X_0(N)$ has good reduction at $p$, and on the reduction $X_0(N)/\mathbb{F}_p$
  the Hecke correspondence is $T_p = F + F^t$, with $F$ the graph of the Frobenius morphism and $F^t$ its transpose
  (Darmon, p. 19); on the Jacobian $J_0(N)$ mod $p$ it reads $T_p = \mathrm{Frob} + \mathrm{Ver}$ with
  $\mathrm{Frob} \circ \mathrm{Ver} = p$;
- the Riemann hypothesis for the curve $X_0(N)/\mathbb{F}_p$, the case of curves of
  [the Weil conjectures](../../../../../AlgebraicGeometry/arithmetic-geometry/weil-conjectures.md): every eigenvalue $\alpha$ of
  $\mathrm{Frob}$ on the $\ell$-adic Tate module of $J_0(N)$, $\ell \ne p$, satisfies $\lvert \alpha \rvert = \sqrt{p}$ under every
  complex embedding;
- the comparison of $T_\ell(J_0(N)) \otimes \mathbb{C}$ with $S_2(\Gamma_0(N)) \oplus \overline{S_2(\Gamma_0(N))}$ as modules over
  the [Hecke endomorphisms](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), and the
  reduction of $J_0(N)$ at $p$, through which an eigenvalue $\lambda$ of $T_p$ on $S_2(\Gamma_0(N))$ is an eigenvalue of
  $\mathrm{Frob} + p\,\mathrm{Frob}^{-1}$ on a common eigenvector, $\lambda = \alpha + p/\alpha = \alpha + \bar{\alpha}$, so
  $\lvert \lambda \rvert \le 2\sqrt{p}$ (worked out here).

## Depends on

- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T_p$
- [Cusp form](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(N))$
- [Congruence subgroup $\Gamma_0(N)$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)

## Proof depends on

- [The Weil conjectures](../../../../../AlgebraicGeometry/arithmetic-geometry/weil-conjectures.md), for $\lvert \alpha \rvert = \sqrt{p}$ on the reduction of $X_0(N)$ at $p$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/hecke-endomorphisms-of-the-modular-jacobian.md), for $T_p$ on $J_0(N)$

The rest of its proof is that of the sources below, as the Expansion describes.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: §2.5, p. 19 ("if $p$ does not divide $N$ then the modular curve $X_0(N)$ has an integral model
  with good reduction at $p$ … and one has $T_p = F + F^t$ on $X_0(N)/\mathbb{F}_p$, where $F$ is the graph of the
  Frobenius morphism in characteristic $p$ and $F^t$ is its transpose"), the relation from which the bound follows.
  The bound for every eigenvalue on $S_2(\Gamma_0(N))$ is deduced here from that relation and the Riemann hypothesis
  for curves; Darmon's text does not state it in this form.
