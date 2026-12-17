# Agol's Virtual Special Theorem

Every word-hyperbolic group $G$ that acts properly and cocompactly by cubical isometries on a $\mathrm{CAT}(0)$ cube complex is virtually special, resolving Thurston's Virtual Haken and Virtual Fibering Conjectures for closed hyperbolic $3$-manifolds.

**Theorem (Agol, 2013; with Groves–Manning).** Let $G$ be a **word-hyperbolic** group acting properly discontinuously and cocompactly by cubical automorphisms on a $\mathrm{CAT}(0)$ cube complex $X$. Then $G$ has a finite-index subgroup $G_0 \le G$ that acts freely on $X$ with quotient $X / G_0$ a compact special cube complex (in particular, $G$ is virtually special).

**Sharpness of hyperbolicity.** Word-hyperbolicity is essential: the Burger–Mozes simple groups (2000) act properly and cocompactly on products of two trees (a $2$-dimensional $\mathrm{CAT}(0)$ cube complex) yet are not residually finite and hence not virtually special.

**Consequence for hyperbolic $3$-manifolds.** Combined with the Kahn–Marković surface subgroup theorem (2012) and the Bergeron–Wise cubulation theorem (2012), every closed hyperbolic $3$-manifold group acts properly and cocompactly on a $\mathrm{CAT}(0)$ cube complex, hence is virtually special — establishing Thurston's Virtual Haken, Virtually Positive First Betti Number, and Virtual Fibering Conjectures.

## Expansion

1. **Wise’s Malnormal Special Quotient Theorem.** Give the precise sufficiently deep filling hypotheses for an almost malnormal family of quasiconvex subgroups of a hyperbolic virtually special group, and prove virtual specialness of the resulting quotients (Wise, Theorem 12.3, cited as Theorem A.10 by Agol). Hyperbolicity of the quotients needs a separate argument with its own assumptions.
2. **Appendix A filling and weak separation.** Expand the proof of Theorem A.1, including the use of Wise’s filling theorem. Its conclusion is a homomorphism to a hyperbolic group that gives a quasiconvex virtually special subgroup finite image and keeps a specified element outside that image. A claim that fillings along hyperplane stabilizers produce cubulated quotients requires a separate statement and proof; it is not a conclusion of Theorem A.1.
3. **Wall separation, colorings, and gluing.** The wall proximity graph and zero-defect criterion give the setup for the coloring argument. Expand Lemma 4.1 and the construction of the possibly infinite-sheeted quotient with compact, embedded, two-sided walls and embedded wall neighborhoods. Then construct the invariant measure on proper colorings, refine the colors, and solve the cubical polyhedron gluing equations to obtain the hierarchy base case. Distinguish genuine crossings from unwanted wall identifications and osculations, and account for what is separated in the finite-sheeted covers.
4. **Dimension induction and the special cover.** The hierarchy class and its finite-kernel lemma support the reduction to a faithful action. Justify the lower-dimensional action of each hyperplane stabilizer and the application of the dimension induction. Account for carrier embedding and almost malnormality, specifying which cover and which family of subgroups have these properties rather than assuming they occur together in an initial finite cover. Trace the malnormal special quotient theorem through Appendix A, then expand the separate induction that glues the colored pieces and the passage from the resulting quasiconvex hierarchy to a finite special cover in Section 8.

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
- [The quasiconvex virtual hierarchy class](quasiconvex-virtual-hierarchy-class.md)
- [Quasiconvex virtual hierarchies lift across finite kernels](qvh-closure-under-finite-kernels.md)
- [The proximity graph of cubical walls](cubical-wall-proximity-graph.md)
- [Zero edge defect characterizes proper coloring measures](zero-defect-coloring-measures.md)

## Sources

- Ian Agol, *The virtual Haken conjecture* (with an appendix by Ian Agol, Daniel Groves, and Jason Fox Manning), Documenta Mathematica 18 (2013), 1045–1087, [DOI 10.4171/dm/421](https://doi.org/10.4171/dm/421).
- Daniel T. Wise, *The Structure of Groups with a Quasiconvex Hierarchy*, Annals of Mathematics Studies 209, Princeton University Press, 2021, [publisher catalog](https://press.princeton.edu/books/paperback/9780691170442/the-structure-of-groups-with-a-quasiconvex-hierarchy).
- Marc Burger and Shahar Mozes, *Lattices in product of trees*, Publications Mathématiques de l'IHÉS 92 (2000), 151–194, [DOI 10.1007/BF02698916](https://doi.org/10.1007/BF02698916).
- Jeremy Kahn and Vladimir Marković, *Immersing almost geodesic surfaces in a closed hyperbolic three manifold*, Annals of Mathematics 175 (2012), 1127–1190, [DOI 10.4007/annals.2012.175.3.4](https://doi.org/10.4007/annals.2012.175.3.4).
- Nicolas Bergeron and Daniel T. Wise, *A boundary criterion for cubulation*, American Journal of Mathematics 134 (2012), 843–859, [DOI 10.1353/ajm.2012.0020](https://doi.org/10.1353/ajm.2012.0020).
