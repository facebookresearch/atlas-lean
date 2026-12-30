# Taylor–Wiles–Kisin patching and R = T modularity lifting theorem

Given a modular odd residual Galois representation $\bar{\rho}$ irreducible on $G_{\mathbb{Q}(\zeta_p)}$, Taylor–Wiles–Kisin patching of deformation rings and Hecke modules over auxiliary Taylor–Wiles primes proves $R_{\mathcal{S}} \xrightarrow{\sim} \mathbb{T}_{\mathcal{S}}$, establishing modularity of all minimally ramified lifts.

Let $p$ be an odd prime, let $E/\mathbb{Q}_p$ be a finite extension with ring of integers $\mathcal{O}$, uniformizer $\varpi$, and residue field $\mathbb{F}$, and let $\bar{\rho} \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\mathbb{F})$ be a continuous odd ($\det \bar{\rho}(c) = -1$) Galois representation such that:

- $\bar{\rho}|_{G_{\mathbb{Q}(\zeta_p)}}$ is absolutely irreducible (the Taylor–Wiles **big-image** hypothesis);
- $\bar{\rho}$ is **modular**, arising from a classical cuspidal Hecke eigenform (so the localized Hecke algebra $\mathbb{T}_{\mathcal{S}}$ at the corresponding maximal ideal $\mathfrak{m}$ is nonzero).

Let $\mathcal{S}$ be a deformation problem specifying local conditions at a finite set of primes (e.g. minimal ramification away from $p$, and Barsotti–Tate / fixed Hodge–Tate weights and inertial type at $p$), with universal (unframed) deformation ring $R_{\mathcal{S}}$, which exists because $\bar{\rho}$ is absolutely irreducible, and corresponding localized Hecke algebra $\mathbb{T}_{\mathcal{S}}$ acting on a space of modular forms / cohomology module $M_{\mathcal{S}}$, linked by the canonical surjection $\phi \colon R_\mathcal{S} \twoheadrightarrow \mathbb{T}_\mathcal{S}$. The framed deformation ring is a power-series ring in three more variables over $R_{\mathcal{S}}$, so it is to be compared with $\mathbb{T}_{\mathcal{S}}[[X_1, X_2, X_3]]$, not with $\mathbb{T}_{\mathcal{S}}$.

**Theorem (Taylor–Wiles–Kisin patching and $R = \mathbb{T}$ automorphy lifting).**

1. **Patching criterion (Taylor–Wiles, Diamond, Fujiwara, Kisin).** By constructing Taylor–Wiles auxiliary sets of primes $Q_n$ (satisfying $q \equiv 1 \pmod{p^n}$ and distinct $\bar{\rho}(\mathrm{Frob}_q)$ eigenvalues) for every $n \ge 1$, the resulting tower of deformation rings $R_{Q_n}$ and Hecke modules $M_{Q_n}$ patches to a local framing ring $R_\infty$ (smooth over the local deformation ring $R^{\mathrm{loc}}$), a power-series ring $S_\infty = \mathcal{O}[[\Delta_\infty]]$ (with the framing variables adjoined when framed rings are patched), and a finitely generated $R_\infty$-module $M_\infty$ that is **free** over $S_\infty$ with $\mathrm{depth}_{R_\infty}(M_\infty) = \dim R_\infty$, recovering $R_{\mathcal{S}} = R_\infty / \mathfrak{a} R_\infty$ and $M_{\mathcal{S}} = M_\infty / \mathfrak{a} M_\infty$.
2. **$R = \mathbb{T}$ and modularity lifting.** In the minimal (unobstructed) case, $\phi \colon R_\mathcal{S} \xrightarrow{\sim} \mathbb{T}_\mathcal{S}$ is an isomorphism of complete intersections; in Kisin's non-minimal / local-deformation-ring generality, the map $R_\mathcal{S}^{\mathrm{red}} \cong \mathbb{T}_\mathcal{S}$ is an isomorphism on every irreducible component of $R^{\mathrm{loc}}$ containing a modular point. Consequently, every continuous lift $\rho \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\mathcal{O})$ of $\bar{\rho}$ satisfying the local conditions of $\mathcal{S}$ and lying on an irreducible component of $R^{\mathrm{loc}}$ containing a modular point (in particular, all potentially Barsotti–Tate lifts in Kisin 2009, Theorem 3.4.11) is modular.

## Expansion

Break into: (1) Mazur's universal deformation ring $R_{\mathcal{S}}$ and tangent-space computation via Galois cohomology $H^1_{\mathcal{S}}(G_{\mathbb{Q}}, \mathrm{ad}^0 \bar{\rho})$; (2) existence of Taylor–Wiles auxiliary prime sets $Q_n$ via the Chebotarev density theorem and Poitou–Tate duality balancing global $H^1$ against dual Selmer $H^1_{\mathcal{S}^\perp}(G_{\mathbb{Q}}, \mathrm{ad}^0 \bar{\rho}(1))$; (3) Diamond–Fujiwara–Kisin ultrafilter / inverse-limit patching on a Taylor–Wiles patching datum producing $S_\infty \to R_\infty \to \mathrm{End}_{S_\infty}(M_\infty)$; (4) Auslander–Buchsbaum depth argument showing $M_\infty$ is maximal Cohen–Macaulay (hence supported on unions of irreducible components of $\mathrm{Spec} R_\infty$); and (5) specialization modulo the augmentation ideal $\mathfrak{a} \subset S_\infty$ to deduce $(R_{\mathcal{S}})^{\mathrm{red}} \cong \mathbb{T}_{\mathcal{S}}$.

## Depends on

- [Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/taylor-wiles-patching/patching-datum.md), for the abstract Taylor–Wiles patching datum $(R, M, S, J_n)$
- [Level of a Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/taylor-wiles-patching/patching-level.md), for the level-$n$ objects of a Taylor–Wiles patching datum
- [Eichler–Shimura congruence relation and isomorphism for modular curves](eichler-shimura-congruence-relation.md), for the Galois representations attached to modular forms supplying the surjection $R_{\mathcal{S}} \twoheadrightarrow \mathbb{T}_{\mathcal{S}}$
- [Galois representations of polarized cuspidal pairs and local–global compatibility](../../../NumberTheory/algebraic-number-theory/galois-representations/local-global-compatibility-for-polarized-pairs.md), for higher-rank polarized automorphic Galois representations in the Barnet-Lamb–Gee–Geraghty–Taylor generalization

## Proof depends on

- [Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/taylor-wiles-patching/patching-datum.md), for the patched ring $R_\infty$ and patched module $M_\infty$
- [Level of a Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/taylor-wiles-patching/patching-level.md), for the diamond-operator freeness at each level $n$
- [Eichler–Shimura congruence relation and isomorphism for modular curves](eichler-shimura-congruence-relation.md), for constructing the modular Hecke module $M_{Q_n}$

## Sources

- R. Taylor and A. Wiles, "Ring-theoretic properties of certain Hecke algebras", Ann. of Math. (2) 141 (1995), 553–572, Theorem 1 and Theorem 2 ([DOI](https://doi.org/10.2307/2118560)).
- M. Kisin, "Moduli of finite flat group schemes, and modularity", Ann. of Math. (2) 170 (2009), 1085–1180, §2–§3, Theorem 3.4.11 ([DOI](https://doi.org/10.4007/annals.2009.170.1085)).
- R. Taylor, "Automorphy for some l-adic lifts of automorphic mod l Galois representations II", Publ. Math. IHÉS 108 (2008), 183–239, Theorem 4.1 ([DOI](https://doi.org/10.1007/s10240-008-0015-2)).
