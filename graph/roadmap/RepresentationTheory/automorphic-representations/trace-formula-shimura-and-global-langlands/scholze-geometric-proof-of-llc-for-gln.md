# Scholze's geometric proof of the local Langlands correspondence for GLₙ

Scholze's geometric proof of the local Langlands correspondence for $\mathrm{GL}_n(F)$ over a $p$-adic field $F$ constructs $\mathrm{rec}_n$ directly from the nearby-cycle cohomology of deformation spaces of $p$-divisible modules via trace-formula comparison on Shimura varieties.

Let $F$ be a finite extension of $\mathbb{Q}_p$ with residue field $\mathbb{F}_q$ and Weil group $W_F$, and let $n \ge 1$ be an integer. Fix a prime $\ell \ne p$ and an isomorphism $\overline{\mathbb{Q}}_\ell \cong \mathbb{C}$.

For each unramified extension $F_r / F$ of degree $r \ge 1$ and each level-$m$ deformation space of one-dimensional $p$-divisible $\mathcal{O}_F$-modules of height $n$ with Drinfeld level structure (extending the Lubin–Tate tower across all Newton strata), the nearby-cycle complex $R\Psi$ carries commuting actions of $\mathrm{GL}_n(\mathcal{O}_F)$ and the Weil group $W_F$.

**Theorem (Scholze's geometric construction of $\mathrm{rec}_n$, 2013).**

1. **Test-function construction via nearby cycles.** For any smooth compactly supported function $h \in C_c^\infty(\mathrm{GL}_n(\mathcal{O}_F))$ and any $\tau \in W_F$ mapping to the $r$-th power of geometric Frobenius ($r \ge 1$), taking traces of $\tau \times h^\vee$, where $h^\vee(g) = h((g^{-1})^{t})$, on the nearby-cycle stalks across the deformation spaces of $p$-divisible $\mathcal{O}_F$-modules defines an explicit twisted test function $\phi_{\tau, h} \in C_c^\infty(\mathrm{GL}_n(F_r))$ whose twisted orbital integrals match the ordinary orbital integrals of a test function $f_{\tau, h} \in C_c^\infty(\mathrm{GL}_n(F))$ satisfying the local character identity

    $$\mathrm{Tr}\bigl(f_{\tau, h} \mid \pi\bigr) = \mathrm{Tr}\bigl(\tau \mid \mathrm{rec}_n(\pi)\bigr)\,\mathrm{Tr}\bigl(h \mid \pi\bigr)$$

    for every irreducible admissible representation $\pi$ of $\mathrm{GL}_n(F)$, bypassing the Igusa-variety cohomology of Harris–Taylor.
2. **Trace-formula comparison and local Langlands.** Embedding these local deformation spaces into the special fibers of simple unitary Shimura varieties of signature $(1, n - 1)$ and comparing the Grothendieck–Lefschetz trace formula with the Arthur–Selberg trace formula constructs the unique bijection $\mathrm{rec}_n \colon \mathcal{A}_n(F) \to \mathcal{G}_n(F)$ satisfying all characterizing axioms of the local Langlands correspondence for $\mathrm{GL}_n(F)$.

## Expansion

The deformation-space step separates the relative Dieudonné parametrization of the special fibers, the definition of Drinfeld level structure, the geometry of the resulting covers, and their equivariant algebraization. The remaining steps are to define $\phi_{\tau,h}$ by nearby-cycle traces, explain its base-change transfer and character identity, give the Shimura-variety trace-formula comparison, and establish uniqueness, bijectivity, and compatibility with local factors.

## Depends on

- [Local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for the statement and characterizing axioms of the local Langlands correspondence for $\mathrm{GL}_n$
- [Construction of the local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/construction-of-the-local-langlands-correspondence.md), for the Harris–Taylor / Henniart construction of $\mathrm{rec}_n$
- [Existence and uniqueness of canonical models of Shimura varieties](canonical-models-of-shimura-varieties.md), for the unitary Shimura varieties realizing the global trace-formula comparison
- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for the global trace formula comparison
- [Drinfeld level structures on one-dimensional ϖ-divisible modules](drinfeld-level-structures-on-varpi-divisible-modules.md), for the level structures on the local deformation spaces

## Proof depends on

- [Construction of the local Langlands correspondence for GLₙ](../../reductive-groups-over-local-fields/representations-of-p-adic-gl-n/construction-of-the-local-langlands-correspondence.md), for the global-to-local reduction and supercuspidal realization
- [Arthur–Selberg invariant trace formula](arthur-selberg-invariant-trace-formula.md), for matching the Lefschetz trace formula with the automorphic side
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](orbital-integrals-and-shalika-germs.md), for comparing orbital integrals of $\phi_{\tau, h}$ and $h$
- [Geometry of Scholze's Drinfeld level deformation spaces](scholze-drinfeld-level-deformation-space-geometry.md), for the finite level covers and their generic-fiber Galois groups
- [Equivariant algebraization of Scholze's Drinfeld level deformation spaces](scholze-equivariant-algebraization-of-drinfeld-level-spaces.md), for the finite-type models used to study nearby cycles

## Sources

- P. Scholze, "The local Langlands correspondence for GLₙ over p-adic fields", Invent. Math. 192 (2013), 663–715, Theorem 1.2 and Theorem 5.1 ([DOI](https://doi.org/10.1007/s00222-012-0420-5)).
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of Mathematics Studies 151, Princeton University Press, 2001, Chapter VII, Theorem VII.1.9 ([DOI](https://doi.org/10.1515/9781400837205)).
- G. Henniart, "Une preuve simple des conjectures de Langlands pour GL(n) sur un corps p-adique", Invent. Math. 139 (2000), 439–455 ([DOI](https://doi.org/10.1007/s002220050012)).
