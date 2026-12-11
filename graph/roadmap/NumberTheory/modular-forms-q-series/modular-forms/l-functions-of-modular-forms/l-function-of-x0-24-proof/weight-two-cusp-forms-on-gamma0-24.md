# Weight-two cusp forms on $\Gamma_0(24)$: a line of Hecke eigenforms, all new

The space $S_2(\Gamma_0(24))$ of [cusp forms](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$
for the [congruence subgroup $\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) has
dimension $1$ over $\mathbb{C}$. Every nonzero $f \in S_2(\Gamma_0(24))$ is an eigenvector of the
[Hecke operator $T(n)$](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
for every integer $n \ge 1$, and lies in the [new subspace](../../oldforms-and-level-raising/new-submodule-gamma0.md) of
$S_2(\Gamma_0(24))$. Hence an $f \in S_2(\Gamma_0(24))$ whose first Fourier coefficient is $a_1(f) = 1$ is a
[normalized newform](../../oldforms-and-level-raising/is-gamma0-newform.md) of weight $2$ and level $24$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Cusp form](../../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(24))$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T(n)$
- [New Submodule Gamma0](../../oldforms-and-level-raising/new-submodule-gamma0.md), for the new subspace
- [Is Gamma0 Newform](../../oldforms-and-level-raising/is-gamma0-newform.md), for normalized newforms

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the genus formula for $X_0(N)$, with which Ligozat's §1.3 (p. 12) computes the genus $p_0(N)$ of $X_N$, and his lists
  $\mathfrak{M}_0$ and $\mathfrak{M}_1$ of the levels of genus $0$ and $1$ (p. 13), with $24 \in \mathfrak{M}_1$ and the
  proper divisors $1, 2, 3, 4, 6, 8, 12$ of $24$ in $\mathfrak{M}_0$;
- the isomorphism $f \mapsto f(z)\,dz$ of the weight-two cusp forms onto the differentials of the first kind on the
  Riemann surface of the group (Ligozat, p. 15), as in
  [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](../../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/cusp-forms-as-one-forms-on-the-modular-jacobian.md);
- the vanishing of $S_2(\Gamma_0(M))$ for the proper divisors $M$ of $24$, which empties the old subspace of
  $S_2(\Gamma_0(24))$, as [No nonzero weight-two cusp forms of level one](../../weight-two-cusp-forms-on-2/s2-gamma0-one-eq-zero.md)
  and [No nonzero weight-two cusp forms on Γ₀(2)](../../weight-two-cusp-forms-on-2/s2-gamma0-2-eq-zero.md) state it for $M = 1, 2$;
- the stability of a line under the Hecke operators, and the identification of the eigenvalue of $T(\ell)$ on $f$ with
  $a_\ell(f)$ when $a_1(f) = 1$.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 16 (« Lorsque $N \in \mathfrak{M}_1$, l'espace vectoriel $\langle\Gamma_0(N),2\rangle_0$ est de dimension 1 sur $\mathbb{C}$, et toute forme parabolique $f$ non nulle est vecteur propre de $T(n)$ pour tout $n$. »);
  p. 12, §1.3 (« Désignons par $p_0(N)$ le genre de $X_N$. ») and « On désigne par $\mathfrak{M}_k$ l'ensemble des entiers $N$ tels que $p_0(N) = k$. »;
  p. 13 (« $\mathfrak{M}_0 = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 25\}$ », « $\mathfrak{M}_1 = \{11, 14, 15, 17, 19, 20, 21, 24, 27, 32, 36, 49\}$ »);
  p. 15 (« On rappelle que l'application $f \mapsto f(z)dz$ est un isomorphisme de $\mathbb{C}$-espaces vectoriels de $\langle G,2\rangle_0$ avec l'espace des formes différentielles de première espèce sur la surface de Riemann associée à $G$. »).
