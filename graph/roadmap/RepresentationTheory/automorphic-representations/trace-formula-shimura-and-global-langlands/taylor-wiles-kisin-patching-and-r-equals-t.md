# Taylor–Wiles–Kisin patching and R = T modularity lifting theorem

Given a modular odd residual Galois representation $\bar{\rho}$ irreducible on $G_{\mathbb{Q}(\zeta_p)}$, Taylor–Wiles–Kisin patching of deformation rings and Hecke modules over auxiliary Taylor–Wiles primes proves $R_{\mathcal{S}} \xrightarrow{\sim} \mathbb{T}_{\mathcal{S}}$, establishing modularity of all minimally ramified lifts.

Let $p$ be an odd prime, let $E/\mathbb{Q}_p$ be a finite extension with ring of integers $\mathcal{O}$, uniformizer $\varpi$, and residue field $\mathbb{F}$, and let $\bar{\rho} \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\mathbb{F})$ be a continuous odd ($\det \bar{\rho}(c) = -1$) Galois representation such that:

- $\bar{\rho}|_{G_{\mathbb{Q}(\zeta_p)}}$ is absolutely irreducible (the Taylor–Wiles **big-image** hypothesis);
- $\bar{\rho}$ is **modular**, arising from a classical cuspidal Hecke eigenform (so the localized Hecke algebra $\mathbb{T}_{\mathcal{S}}$ at the corresponding maximal ideal $\mathfrak{m}$ is nonzero).

Let $\mathcal{S}$ be a deformation problem specifying local conditions at a finite set of primes (e.g. minimal ramification away from $p$, and Barsotti–Tate / fixed Hodge–Tate weights and inertial type at $p$), with universal framed/unframed deformation ring $R_{\mathcal{S}}$ and corresponding localized Hecke algebra $\mathbb{T}_{\mathcal{S}}$ acting on a space of modular forms / cohomology module $M_{\mathcal{S}}$, linked by the canonical surjection $\phi \colon R_\mathcal{S} \twoheadrightarrow \mathbb{T}_\mathcal{S}$.

**Theorem (Taylor–Wiles–Kisin patching and $R = \mathbb{T}$ automorphy lifting).**

1. **Patching criterion (Taylor–Wiles, Diamond, Fujiwara, Kisin).** By constructing Taylor–Wiles auxiliary sets of primes $Q_n$ (satisfying $q \equiv 1 \pmod{p^n}$ and distinct $\bar{\rho}(\mathrm{Frob}_q)$ eigenvalues) for every $n \ge 1$, the resulting tower of deformation rings $R_{Q_n}$ and Hecke modules $M_{Q_n}$ patches to a local framing ring $R_\infty$ (smooth over the local deformation ring $R^{\mathrm{loc}}$), a power-series ring $S_\infty = \mathcal{O}[[\Delta_\infty]]$, and a finitely generated $R_\infty$-module $M_\infty$ that is **free** over $S_\infty$ with $\mathrm{depth}_{R_\infty}(M_\infty) = \dim R_\infty$, recovering $R_{\mathcal{S}} = R_\infty / \mathfrak{a} R_\infty$ and $M_{\mathcal{S}} = M_\infty / \mathfrak{a} M_\infty$.
2. **$R = \mathbb{T}$ and modularity lifting.** In the minimal (unobstructed) case, $\phi \colon R_\mathcal{S} \xrightarrow{\sim} \mathbb{T}_\mathcal{S}$ is an isomorphism of complete intersections; in Kisin's non-minimal / local-deformation-ring generality, the map $R_\mathcal{S}^{\mathrm{red}} \cong \mathbb{T}_\mathcal{S}$ is an isomorphism on every irreducible component of $R^{\mathrm{loc}}$ containing a modular point. Consequently, every continuous lift $\rho \colon G_{\mathbb{Q}} \to \mathrm{GL}_2(\mathcal{O})$ of $\bar{\rho}$ satisfying the local conditions of $\mathcal{S}$ and lying on an irreducible component of $R^{\mathrm{loc}}$ containing a modular point (in particular, all potentially Barsotti–Tate lifts in Kisin 2009, Theorem 3.4.11) is modular.

## Expansion

1. **Global deformation theory.** The relative generator bound computes the framed tangent contribution with trivial local restrictions. Establish Mazur's representability for the global deformation problem $\mathcal S$ and identify the unframed fixed-determinant tangent space with $H^1_{\mathcal S}(G_{\mathbb Q},\operatorname{ad}^0\bar\rho)$ for the specified local conditions.
2. **Auxiliary primes.** Wiles's formula supplies the Selmer dimension balance. Use Poitou–Tate duality and Chebotarev to construct $Q_n$ for every $n\ge1$, with $q\equiv1\pmod{p^n}$ and distinct residual Frobenius eigenvalues for each $q\in Q_n$. Show how restrictions at these primes control the dual Selmer group $H^1_{\mathcal S^\perp}(G_{\mathbb Q},\operatorname{ad}^0\bar\rho(1))$.
3. **Patching.** Starting from the patching datum and its levels, give the Diamond–Fujiwara–Kisin inverse-limit or ultrafilter construction of $S_\infty\to R_\infty\to\operatorname{End}_{S_\infty}(M_\infty)$. Establish the power series description of $R_\infty$ over the local deformation ring, the freeness of $M_\infty$ over $S_\infty$, and compatibility with the finite-level maps.
4. **Depth and support.** The full-depth lemma identifies the support as a union of components once the depth bound is known. Establish that bound from the patched module's freeness and the dimension count for $R_\infty$. In an argument using Auslander–Buchsbaum, specify the ring over which finite projective dimension is established; it cannot be assumed over a singular patched ring.
5. **Augmentation and the Hecke comparison.** Identify the quotients by the augmentation ideal $\mathfrak a\subset S_\infty$ with the original deformation ring and Hecke module, and establish near faithfulness on the components being compared. The quotient lemma then preserves near faithfulness under specialization. Identify the kernel of the action with the kernel of the map to the Hecke algebra and justify the reduced comparison $(R_{\mathcal S})^{\mathrm{red}}\cong\mathbb T_{\mathcal S}$ on those components.

## Depends on

- [Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/taylor-wiles-patching/patching-datum.md), for the abstract Taylor–Wiles patching datum $(R, M, S, J_n)$
- [Level of a Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/taylor-wiles-patching/patching-level.md), for the level-$n$ objects of a Taylor–Wiles patching datum
- [Eichler–Shimura congruence relation and isomorphism for modular curves](eichler-shimura-congruence-relation.md), for the Galois representations attached to modular forms supplying the surjection $R_{\mathcal{S}} \twoheadrightarrow \mathbb{T}_{\mathcal{S}}$
- [Galois representations attached to polarized regular algebraic cuspidal representations over CM fields](../../../NumberTheory/algebraic-number-theory/galois-representations/galois-representations-attached-to-polarized-cuspidal-representations.md), for higher-rank polarized automorphic Galois representations in the Barnet-Lamb–Gee–Geraghty–Taylor generalization

## Proof depends on


- [Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/taylor-wiles-patching/patching-datum.md), for the patched ring $R_\infty$ and patched module $M_\infty$
- [Level of a Taylor–Wiles patching datum](../../../NumberTheory/modular-forms-q-series/modular-forms/taylor-wiles-patching/patching-level.md), for the diamond-operator freeness at each level $n$
- [Eichler–Shimura congruence relation and isomorphism for modular curves](eichler-shimura-congruence-relation.md), for constructing the modular Hecke module $M_{Q_n}$
- [Relative generators for a framed global deformation ring](framed-deformation-generator-bound.md)
- [Wiles's formula for Selmer groups](../../../NumberTheory/algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/greenberg-wiles-formula.md)
- [Full depth forces support on irreducible components](full-depth-module-support.md)
- [Near faithfulness survives specialization](nearly-faithful-module-quotient.md)

## Sources

- R. Taylor and A. Wiles, "Ring-theoretic properties of certain Hecke algebras", Ann. of Math. (2) 141 (1995), 553–572, Theorem 1 and Theorem 2 ([DOI](https://doi.org/10.2307/2118560)).
- M. Kisin, "Moduli of finite flat group schemes, and modularity", Ann. of Math. (2) 170 (2009), 1085–1180, §2–§3, Theorem 3.4.11 ([DOI](https://doi.org/10.4007/annals.2009.170.1085)).
- R. Taylor, "Automorphy for some l-adic lifts of automorphic mod l Galois representations II", Publ. Math. IHÉS 108 (2008), 183–239, Theorem 4.1 ([DOI](https://doi.org/10.1007/s10240-008-0015-2)).
