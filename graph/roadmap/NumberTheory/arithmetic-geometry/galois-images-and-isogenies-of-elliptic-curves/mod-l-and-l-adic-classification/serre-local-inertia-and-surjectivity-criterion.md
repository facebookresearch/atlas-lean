# Serre's local inertia description and l-adic surjectivity criterion

At a prime $\ell \ge 5$ unramified in $K$ of good reduction (or multiplicative Tate reduction), the action of tame inertia $I_{\ell, t}$ on $E[\ell]$ is governed by fundamental characters of level $1$ or $2$, and surjectivity of $\bar{\rho}_{E,\ell}$ automatically lifts to $\rho_{E,\ell^\infty}(G_K) = \mathrm{GL}_2(\mathbb{Z}_\ell)$ when $\det \rho_{E,\ell^\infty}$ is surjective (e.g. $K = \mathbb{Q}$).

**Theorem (Serre, 1972, §1.11–§1.12; Serre, 1998, Ch. IV Lemma 3).** Let $K$ be a number field, let $\ell \ge 5$ be a prime unramified in $K$, and let $E/K$ be an elliptic curve.

1. (**Tame inertia at $\mathfrak{p} \mid \ell$**) Let $I_{\mathfrak{p}}$ be an inertia group at a prime $\mathfrak{p} \mid \ell$ of $K$ where $E$ has good reduction, with tame quotient $I_t$ and fundamental characters $\psi_1 \colon I_t \to \mathbb{F}_\ell^\times$ (of level $1$, equal to $\chi_{\mathrm{cyc},\ell}|_{I_t}$) and $\psi_2, \psi_2^\ell \colon I_t \to \mathbb{F}_{\ell^2}^\times$ (of level $2$).
   - If $E$ has **good ordinary** reduction at $\mathfrak{p}$, then $\bar{\rho}_{E,\ell}|_{I_{\mathfrak{p}}}$ is upper triangular with subcharacter $\psi_1 = \chi_{\mathrm{cyc},\ell}|_{I_{\mathfrak{p}}}$ (coming from the connected subgroup $\mu_\ell$) and trivial quotient character on inertia.
   - If $E$ has **good supersingular** reduction at $\mathfrak{p}$, then $\bar{\rho}_{E,\ell}|_{I_{\mathfrak{p}}}$ is irreducible over $\mathbb{F}_\ell$ and acts via $\psi_2 \oplus \psi_2^\ell$ over $\mathbb{F}_{\ell^2}$, so its image contains a cyclic non-split Cartan subgroup of order $\ell^2 - 1$.
2. (**$\ell$-adic lifting for $\ell \ge 5$**) For every prime $\ell \ge 5$, if a closed subgroup $H \subseteq \mathrm{SL}_2(\mathbb{Z}_\ell)$ surjects onto $\mathrm{SL}_2(\mathbb{F}_\ell)$, then $H = \mathrm{SL}_2(\mathbb{Z}_\ell)$. Consequently, whenever $\bar{\rho}_{E, \ell}(G_K) = \mathrm{GL}_2(\mathbb{F}_\ell)$ and $\det(\rho_{E,\ell^\infty}(G_K)) = \mathbb{Z}_\ell^\times$ (for instance over $K = \mathbb{Q}$), one has $\rho_{E, \ell^\infty}(G_K) = \mathrm{GL}_2(\mathbb{Z}_\ell)$.

## Expansion

A formalizable breakdown requires:

- Raynaud's classification of finite flat group schemes of type $(\ell, \dots, \ell)$ over $\mathbb{Z}_\ell$ and computation of tame inertia characters on $E[\ell]$ in the ordinary and supersingular cases (Serre 1972, Propositions 11 and 12);
- the Tate curve uniformization for multiplicative reduction ($v_{\mathfrak{p}}(j(E)) < 0$) producing transvections in $\bar{\rho}_{E,\ell}(I_{\mathfrak{p}})$ when $\ell \nmid v_{\mathfrak{p}}(j(E))$;
- Frattini-subgroup / Lie-algebra proof of Serre's Lemma 3 ($H \subseteq \mathrm{SL}_2(\mathbb{Z}_\ell)$ surjecting mod $\ell$ equals $\mathrm{SL}_2(\mathbb{Z}_\ell)$ for $\ell \ge 5$).

## Depends on

- [Adelic Galois representation of an elliptic curve](../adelic-galois-representations/adelic-galois-representation-of-elliptic-curve.md)
- [Dickson's classification of subgroups of GL_2(F_l)](dickson-maximal-subgroups-of-gl2-fl.md)
- [Supersingularity and divisibility of the Frobenius trace](../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md)

## Proof depends on

- [Dickson's classification of subgroups of GL_2(F_l)](dickson-maximal-subgroups-of-gl2-fl.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](../adelic-galois-representations/weil-pairing-and-cyclotomic-determinant.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, §1.11–§1.12, Propositions 11–13, <https://doi.org/10.1007/BF01405086>.
- Jean-Pierre Serre, *Abelian $\ell$-adic Representations and Elliptic Curves*, 2nd ed., A K Peters, 1998, Chapter IV, §3.4, Lemma 3, <https://doi.org/10.1201/9781439863862>.
