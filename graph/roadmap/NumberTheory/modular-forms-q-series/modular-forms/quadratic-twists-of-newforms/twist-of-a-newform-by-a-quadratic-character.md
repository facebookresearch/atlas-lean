# The twist of a weight-two newform by a quadratic character

Let $f = \sum_{n \ge 1} a_n(f) q^n$ be a [normalized newform](../oldforms-and-level-raising/is-gamma0-newform.md) of
weight $2$ and level $N$: a newform of weight $2$ for $\Gamma_0(N)$ that is an eigenfunction of the
[Hecke operators](../hecke-operators/hecke-operator.md) $T_p$ for the primes $p \nmid N$, with $a_1(f) = 1$. Let $\chi$
be a primitive quadratic Dirichlet character of conductor $d$.

Then there are a unique integer $N_\chi \ge 1$ and a unique normalized newform $f \otimes \chi$ of weight $2$ and
level $N_\chi$ such that $a_p(f \otimes \chi) = a_p(f) \chi(p)$ for all but finitely many primes $p$. The newform
$f \otimes \chi$ is the twist of $f$ by $\chi$.

## Expansion

This node is still to be broken down. A good expansion states and links, each with a source that proves it:

- the existence and uniqueness of the newform attached to an eigenform away from finitely many primes (strong
  multiplicity one for $\Gamma_0(N)$; the
  [multiplicity one](../newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/multiplicity-one-for-weight-two-newforms.md)
  page covers a fixed level and the new subspace only);
- the twisting operator on $q$-expansions by a character and its effect on the level.

Oesterlé recalls the statement in §2.2 from Vignéras's account, without proof. The
[folder page](README.md) records what the explicit twist gives when $d$ is prime to $N$.

## Depends on

- [Is Gamma0 Newform](../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms of weight $2$ and level $N$
- [Hecke operator](../hecke-operators/hecke-operator.md), for the eigenform condition
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the Hecke operators $T_p$ on weight-two forms for $\Gamma_0(N)$
- [Existence and uniqueness of the primitive character inducing a Dirichlet character](../../../zeta-l-functions/dirichlet-l-functions/conductors-and-primitive-dirichlet-characters/primitive-character-is-primitive-and-uni.md), for primitive Dirichlet characters and their conductor
- [Prime number](../../../primes-primality/prime-number.md)

## Proof depends on

- [Multiplicity one for weight-two newforms](../newform-goldfeld-oesterle-conditions-proof/weight-two-newform-euler-product-and-sign-proof/atkin-lehner-theory-of-weight-two-newforms-proof/multiplicity-one-for-weight-two-newforms.md), for the uniqueness of a newform of a given level with given eigenvalues

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): §2.2 (p. 313), which says that for a normalized newform $f$ of weight $2$ and level $N$ and a primitive quadratic Dirichlet character $\chi$ of conductor $d$ there exist an integer $N_\chi \ge 1$ and a normalized newform $f \otimes \chi$ of weight $2$ and level $N_\chi$ whose $p$-th coefficient is $a_p(f)\chi(p)$ for almost every prime $p$, that these conditions determine $N_\chi$ and $f \otimes \chi$ uniquely, and that $f \otimes \chi$ is called the twist of $f$ by $\chi$; §2.1 (p. 312) for the normalized newforms of weight $2$ and level $N$ (newforms for $\Gamma_0(N)$, eigenfunctions of $T_p$ for $p \nmid N$, first coefficient $1$).
- M.-F. Vignéras, *Valeur au centre de symétrie des fonctions L associées aux formes modulaires*, Séminaire Delange–Pisot–Poitou 1979–80, Birkhäuser, as cited by Oesterlé, p. 313 (not read).
