# Agol's Virtual Special Theorem

Every word-hyperbolic group $G$ that acts properly and cocompactly by cubical isometries on a $\mathrm{CAT}(0)$ cube complex is virtually special, resolving Thurston's Virtual Haken and Virtual Fibering Conjectures for closed hyperbolic $3$-manifolds.

**Theorem (Agol, 2013; with Groves–Manning).** Let $G$ be a **word-hyperbolic** group acting properly discontinuously and cocompactly by cubical automorphisms on a $\mathrm{CAT}(0)$ cube complex $X$. Then $G$ has a finite-index subgroup $G_0 \le G$ that acts freely on $X$ with quotient $X / G_0$ a compact special cube complex (in particular, $G$ is virtually special).

**Sharpness of hyperbolicity.** Word-hyperbolicity is essential: the Burger–Mozes simple groups (2000) act properly and cocompactly on products of two trees (a $2$-dimensional $\mathrm{CAT}(0)$ cube complex) yet are not residually finite and hence not virtually special.

**Consequence for hyperbolic $3$-manifolds.** Combined with the Kahn–Marković surface subgroup theorem (2012) and the Bergeron–Wise cubulation theorem (2012), every closed hyperbolic $3$-manifold group acts properly and cocompactly on a $\mathrm{CAT}(0)$ cube complex, hence is virtually special — establishing Thurston's Virtual Haken, Virtually Positive First Betti Number, and Virtual Fibering Conjectures.

## Expansion

Decompose Agol's proof (2013) into four major components:

1. **Wise's Malnormal Special Quotient Theorem (Wise 2021, Theorem 12.3)**: if $G$ is hyperbolic and virtually special and $\{H_1, \dots, H_k\}$ is an almost malnormal family of quasiconvex subgroups, then sufficiently deep Dehn fillings $G / \langle\!\langle \dot{H}_1, \dots, \dot{H}_k \rangle\!\rangle$ remain hyperbolic and virtually special.
2. **Groves–Manning hyperbolic Dehn filling for cubulated groups (Agol 2013, Appendix A, Theorem A.1)**: filling along deep finite-index subgroups of hyperplane stabilizers preserves hyperbolicity and produces cubulated quotients.
3. **Weak separation and finite cubical colorings (Agol 2013, Sections 4–7)**: establishing weak separability of hyperplane stabilizers via wallspace / polyhedral gluing decompositions of $X$ and finite-index covers separating crossing and osculating hyperplanes.
4. **Induction on maximal cube dimension $\dim X$**: applying the inductive hypothesis to lower-dimensional hyperplane stabilizers $H$, passing to a finite cover where hyperplane carriers embed with almost malnormal stabilizers, and invoking the Malnormal Special Quotient Theorem to obtain a finite special cover of $X$.

## Depends on

- [Word-hyperbolic groups](../../hyperbolic-groups/is-hyperbolic.md)
- [Metric cube complexes and Gromov's link condition](metric-cube-complex-and-gromov-link-condition.md)
- [Haglund–Wise special cube complexes](haglund-wise-special-cube-complex.md)
- [Linearity and quasiconvex subgroup separability of virtually special groups](virtually-special-groups-and-separability.md)

## Proof depends on

- [Hyperplanes and halfspaces in CAT(0) cube complexes](hyperplanes-and-halfspaces-in-cat0-cube-complexes.md)
- [Embedded convex hyperplanes of smaller dimension](embedded-midcube-hyperplanes.md): use the lower dimension in the induction on hyperplane stabilizers.
- [The convex product carrier of a hyperplane](convex-product-carrier.md): use the product neighborhoods in the universal cover.
- [Local isometries of special cube complexes into RAAG Salvetti complexes](haglund-wise-special-embedding-into-raags.md)
- [Linearity and quasiconvex subgroup separability of virtually special groups](virtually-special-groups-and-separability.md)

## Sources

- Ian Agol, *The virtual Haken conjecture* (with an appendix by Ian Agol, Daniel Groves, and Jason Fox Manning), Documenta Mathematica 18 (2013), 1045–1087, [DOI 10.4171/dm/421](https://doi.org/10.4171/dm/421).
- Daniel T. Wise, *The Structure of Groups with a Quasiconvex Hierarchy*, Annals of Mathematics Studies 209, Princeton University Press, 2021, [publisher catalog](https://press.princeton.edu/books/paperback/9780691170442/the-structure-of-groups-with-a-quasiconvex-hierarchy).
- Marc Burger and Shahar Mozes, *Lattices in product of trees*, Publications Mathématiques de l'IHÉS 92 (2000), 151–194, [DOI 10.1007/BF02698916](https://doi.org/10.1007/BF02698916).
- Jeremy Kahn and Vladimir Marković, *Immersing almost geodesic surfaces in a closed hyperbolic three manifold*, Annals of Mathematics 175 (2012), 1127–1190, [DOI 10.4007/annals.2012.175.3.4](https://doi.org/10.4007/annals.2012.175.3.4).
- Nicolas Bergeron and Daniel T. Wise, *A boundary criterion for cubulation*, American Journal of Mathematics 134 (2012), 843–859, [DOI 10.1353/ajm.2012.0020](https://doi.org/10.1353/ajm.2012.0020).
