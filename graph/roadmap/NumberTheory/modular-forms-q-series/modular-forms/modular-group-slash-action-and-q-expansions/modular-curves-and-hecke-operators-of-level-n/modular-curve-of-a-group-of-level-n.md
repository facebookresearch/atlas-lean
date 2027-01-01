# Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$

Let $N$ be a positive integer. A **group of level $N$** is a subgroup $\Gamma$ of
$\mathrm{SL}_2(\mathbb{Z})$ with $\Gamma_1(N) \subseteq \Gamma \subseteq \Gamma_0(N)$. Such a $\Gamma$ acts by linear
fractional transformations on $\mathfrak{H}^* = \mathfrak{H} \cup \mathbb{P}^1(\mathbb{Q})$, the union of the
upper half-plane and the cusps, and the quotient $\mathfrak{H}^*/\Gamma$, with its usual complex structure
(local parameters at the cusps and at the elliptic points), is a compact Riemann surface.

Write $\mathbb{A} = (\prod'_p \mathbb{Q}_p) \times \mathbb{R}$ for the adele ring of $\mathbb{Q}$:
$a = ((a_p)_p,a_\infty)$ has $a_p \in \mathbb{Z}_p$ for all but finitely many primes $p$.
View $\mathrm{GL}_2(\mathbb{Q})$ diagonally in $\mathrm{GL}_2(\mathbb{A})$ and $\mathbb{Q}^\times$
as the rational scalar matrices. For $x \in \mathrm{GL}_2(\mathbb{A})$, write $x_p$ and $x_\infty$
for its $p$-adic and real components. The group $U_N$ consists of those $x$ with $\det x_\infty > 0$
such that, at every prime $p$, the matrix $x_p$ lies in $\mathrm{GL}_2(\mathbb{Z}_p)$ and its
bottom row is congruent to $(0,1)$ modulo $N\mathbb{Z}_p$. Put $S = \mathbb{Q}^\times U_N \Gamma$. Then

$$U_N \cap \mathrm{SL}_2(\mathbb{Z}) = \Gamma_1(N), \qquad
S \cap \mathrm{GL}_2(\mathbb{Q}) = \mathbb{Q}^\times \Gamma.$$

The **modular curve** $X_\Gamma$ is Shimura's **standard model** of $\mathfrak{H}^*/\Gamma$ over $\mathbb{Q}$:
the curve $V_S$ over $\mathbb{Q}$ of his *Introduction to the arithmetic theory of automorphic
functions*, §7.3 (p. 155), for the subgroup $S$ of $\mathrm{GL}_2(\mathbb{A})$ (Shimura's $G_{\mathbb{A}}$),
together with its identification of the compact Riemann surface $V_S(\mathbb{C})$ with
$\mathfrak{H}^*/\Gamma$. It is a curve over $\mathbb{Q}$, that is, a $\mathbb{Q}$-scheme that is proper,
smooth of relative dimension $1$ and geometrically irreducible. A curve over $\mathbb{Q}$ with an
isomorphism of its complex points with $\mathfrak{H}^*/\Gamma$ is not determined by that isomorphism
(a quadratic twist of an elliptic curve over $\mathbb{Q}$ has the same complex points), so
$X_\Gamma$ means this particular curve $V_S$. The Jacobian of $X_\Gamma$ is Shimura's jacobian
variety $J$ of $\mathfrak{H}^*/\Gamma$, which is thereby defined over $\mathbb{Q}$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](congruence-subgroup-gamma0.md)
- [Congruence subgroup $\Gamma_1(N)$](congruence-subgroup-gamma1.md)
- [The upper half-plane](../../../../../Analysis/complex-analysis/geometric-function-theory/the-open-complex-upper-half-plane/a-complex-coordinate-of-strictly-positive-height.md), for $\mathfrak{H}$
- [Fractional linear action](../../../../../Analysis/complex-analysis/geometric-function-theory/the-real-general-linear-action-on-the-upper-half/fractional-linear-action-with-a-sign-correction.md), for the action of $\Gamma$ on $\mathfrak{H}$
- [Adele ring of the rationals](../../../../arithmetic-geometry/hasse-principle-for-random-fano-hypersurfaces/untitled.md)
- [Adelic general linear group](../../../../algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/adelic-gl2.md), for $\mathrm{GL}_2(\mathbb{A})$
- [Diagonal homomorphism](../../../../algebraic-number-theory/adeles-class-field-theory/adeles-and-ideles/global-points.md), for $\mathrm{GL}_2(\mathbb{Q}) \hookrightarrow \mathrm{GL}_2(\mathbb{A})$
- [The ring of p-adic integers](../../../../p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), for $\mathrm{GL}_2(\mathbb{Z}_p)$
- [Level ideal](../../../../not-yet-classified/adelic-lift/rat-level.md), for $(N)$ in the ring of integers of $\mathbb{Q}$
- [Finite adelic level subgroup](../../../../not-yet-classified/adelic-level/finite-level-one.md), for the finite part of $U_N$ at $(N)$
- [Real component of an adelic matrix](../../../../not-yet-classified/adelic-lift/rat-arch-gl2.md), for $x_\infty$
- [Jacobian of a smooth proper curve](../../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-curves/jacobian.md), for the Jacobian of $X_\Gamma$
- [Jacobian of a compact Riemann surface](../../../../../AlgebraicGeometry/algebraic-curves/jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/jacobian.md), for the Jacobian of $\mathfrak{H}^*/\Gamma$

## Proof depends on

- [Localization at a prime as a preimage of the completed valuation ring](../../../../../RingTheory/dedekind-domains/completions-of-dedekind-domains-at-primes/valuation-subring-at-prime-eq-comap-adic.md), for $\mathbb{Z}_{(p)} \subseteq \mathbb{Q}$
- [An ideal in the fraction field as the intersection of its localizations](../../../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/eq-i-inf-localized-at-maximal.md), for $\mathbb{Z}$ and $N\mathbb{Z}$ in $\mathbb{Q}$

## Expansion

This node is still to be broken down. A good expansion states and links:

- the compact Riemann surface $\mathfrak{H}^*/\Gamma$ of a finite-index subgroup $\Gamma$ of
  $\mathrm{SL}_2(\mathbb{Z})$: the topology of $\mathfrak{H}^*$, the charts at the cusps and the elliptic
  points, compactness and connectedness;
- the subgroup $S$ for the level condition above and its rational points
  $\mathrm{GL}_2(\mathbb{Q}) \cap S = \mathbb{Q}^\times \Gamma$;
- the field of [modular functions](../../modular-functions/is-modular-function.md) of level $N$
  and the $\mathrm{GL}_2(\mathbb{A})$-action (including its domain) from
  which Shimura's *Introduction* defines the curve $V_S$ over $\mathbb{Q}$ (§7.3, p. 155, as cited by
  Shimura 1973, pp. 532–533), with the identification of $V_S(\mathbb{C})$ with $\mathfrak{H}^*/\Gamma$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §0, p. 523 (groups of level
  $N$, $\mathfrak{H}^*$ and the jacobian variety $J$ of $\mathfrak{H}^*/\Gamma$); §1, p. 526 ("As shown in
  [11, §7.3], there is a 'standard model' of $\mathfrak{H}^*/\Gamma$ defined over $\mathbb{Q}$ (see also §4
  below), so that $J$ can naturally be defined over $\mathbb{Q}$"); §4, p. 532 (the groups $U_N$ and
  $S = \mathbb{Q}^\times U_N \Gamma$, introduced with "Using the notation of [11, §7.3], let us define
  subgroups $U_N$ and $S$ of $G_{\mathbb{A}}$"), and p. 533 ($G_{\mathbb{Q}} \cap S = \mathbb{Q}^\times \Gamma$, and
  "we take $V_S$, $V_{S'}$ of [11, p. 155] as models of $\mathfrak{H}^*/\Gamma$, $\mathfrak{H}^*/\Gamma'$").
- G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publ. Math. Soc.
  Japan 11, Iwanami Shoten and Princeton University Press, 1971: §7.3 and p. 155, as cited in
  Shimura (1973) above; not read for this page.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the adelic conventions:
  `NumberField.AdeleRing`, `NumberField.InfiniteAdeleRing`, `IsDedekindDomain.FiniteAdeleRing`,
  `Rat.isReal_infinitePlace` and `Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn`.
