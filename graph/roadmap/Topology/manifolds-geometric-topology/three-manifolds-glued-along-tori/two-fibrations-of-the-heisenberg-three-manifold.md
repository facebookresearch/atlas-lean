# Two fibrations of the integral Heisenberg three-manifold

One compact three-manifold can be a circle bundle without a section and a torus bundle with a section. What changes is the projection. Give $H=\mathbb R^3$ the multiplication

$$(x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').$$

Let $N=\Gamma\backslash H$ be the quotient on the **left** by the integer triples. Orient $N$ by $dx\wedge dy\wedge dz$ and use $\mathbb R/\mathbb Z$ for the positively oriented circle. The map $p([x,y,z])=(x,y)\bmod\mathbb Z^2$ is a principal circle bundle with no continuous section. The map $q([x,y,z])=x\bmod\mathbb Z$ is a torus bundle with a smooth section. The area form on the base of $p$ pulls back to an exact form, yet the two tori above its coordinate circles detect a basis of the ordinary real de Rham cohomology in degree two.

## Expansion

- **Fibre geometry.** For $p$, show that translation in $z$ modulo one is free and transitive on each fibre, and construct principal-bundle charts by lifting small rectangles in the base. For $q$, use the fixed origin of the return map to construct the smooth section $t\mapsto[t,0,0]$. Compute the induced map on the first integral homology of the fibre in the ordered coordinates $(y,z)$; its nontrivial action rules out a product bundle.
- **Section obstruction and integral homology.** Identify the quotient map from the contractible group $H$ as the universal covering, and identify $Z$ with one positive turn of the central fibre. Every lift of either horizontal generator differs from the chosen lift by a power of $Z$, so the commutator stays equal to $Z\ne 1$. A continuous section would split the map on fundamental groups and give commuting lifts. In the mapping-torus calculation, show that the image of $A_*-I$ is precisely the integral $z$-coordinate line, so the central fibre vanishes in first homology, while the section supplies the independent base-circle class.
- **Closed two-forms and periods.** Identify $p^*(dx\wedge dy)$ with $-d\gamma$, note that $\gamma$ is not closed, and verify that $\alpha\wedge\gamma$ and $\beta\wedge\gamma$ are closed. The inverse images $T_x$ and $T_y$ of the $x$- and $y$-coordinate circles through the origin carry orientations $(x,z)$ and $(y,z)$, respectively; $T_y=q^{-1}(0)$. Compute the periods on their unit parameter squares: the restrictions in the displayed order are $(dx\wedge dz,0)$ on $T_x$ and $(0,dy\wedge dz)$ on $T_y$. The resulting identity matrix and Stokes’ theorem give independence in ordinary real de Rham cohomology.
- **Bases and products.** Lift a closed one-form to $H$ and take a primitive $f$ by radial homotopy. The constant differences $f\circ L_g-f$, with $L_g$ left multiplication by $g\in\Gamma$, give a character unchanged by exact forms; a zero character makes $f$ descend. Compute the abelianization as $\mathbb Z^2$ and check that $a=[\alpha]$ and $b=[\beta]$ give its coordinate characters. Compactness identifies ordinary and compactly supported cohomology, and finite-cover wedge duality gives degree-two dimension two, so the period calculation makes $u=[\alpha\wedge\gamma]$ and $v=[\beta\wedge\gamma]$ a basis. Connectedness gives the degree-zero unit. Integration over the unit cube gives $w=[\alpha\wedge\beta\wedge\gamma]$ integral one and hence a degree-three basis. Check $a^2=b^2=ab=au=bv=0$, $av=w$, and $bu=-w$; the rest follow from graded commutativity and dimension.
- **Finite smooth cover for duality.** Project a finite cover of the closed unit cube by open boxes of half-width $\varepsilon<1/20$ centered in the cube. For a translate of a second box to meet a fixed box, each horizontal lattice coordinate lies in an interval of length $4\varepsilon$ and $|i|\le 1$. The possible vertical lattice coordinates then lie in an interval of length at most $(4+2|i|)\varepsilon<1$. This gives injectivity on each box and identifies every nonempty finite overlap with a bounded open convex polyhedron. For affine slacks $h_r>0$ defining such a polyhedron, show that $-\sum_r\log h_r$ diverges at its boundary and has positive definite Hessian because the normals span $\mathbb R^3$. Subtracting any linear functional gives a unique interior minimum. The gradient is therefore bijective onto $\mathbb R^3$, and the inverse function theorem makes it a diffeomorphism.

## Depends on


- [Model space of the two-torus](../fragmentation-norms-on-surface-diffeomorphism-gr/torus-model.md)
- [Closed two-forms modulo exact two-forms](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/manifold-differential-forms/de-rham-h2.md)
- [Integral of a compactly supported top form](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)
- [The integral Heisenberg three-manifold](integral-heisenberg-quotient.md)

## Proof depends on


- [Integral homology of torus mapping tori](integral-homology-of-torus-mapping-tori.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [Radial homotopy on a star-shaped open set](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/radial-homotopy-on-a-star-shaped-open.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Wedge duality from a finite smooth cover](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/finite-cover-wedge-duality.md)
- [Fundamental group of the integral Heisenberg three-manifold](heisenberg-fundamental-group.md)
- [The torus return map of the Heisenberg three-manifold](heisenberg-torus-return.md)
- [Structure equations for the Heisenberg coframe](heisenberg-invariant-coframe.md)

## Sources

- [Fernández and Muñoz, *The Geography of Non-formal Manifolds*](https://arxiv.org/pdf/math/0404527#page=4), §3, especially equation (2), author PDF pp. 3–4: the integer lattice, central circle bundle, commutator and invariant forms on the left quotient.
- [Hannabuss, Mathai and Thiang, *T-duality trivializes bulk-boundary correspondence: the parametrised case*](https://ora.ox.ac.uk/objects/uuid:5d89cade-9276-4cf4-bb82-244f9cfa0155/files/m38b0bf2cbf9bb53a886810adb9451b30), §§3.1–3.3, (3.3) and (3.12)–(3.15), and §4.1.4, author PDF pp. 6, 8–9 and 12: the central extension, torus return and top class. Their convention is a right quotient; interchanging the two horizontal coordinates identifies it with the left quotient here.
- [Hull and Szabo, *Noncommutative gauge theories on D-branes in non-geometric backgrounds*](https://doi.org/10.1007/JHEP09(2019)051), §§3–4, (3.7)–(3.10), (4.1)–(4.8) and the following paragraph, printed pp. 9–11 ([author PDF pp. 10–12](https://arxiv.org/pdf/1903.04947#page=10)): global forms and the two geometric cycles. In (4.6)–(4.8), set $m=-1$ and write their coordinates $(x,y^2,y^1)$ as $(x,y,z)$. Then $\zeta^1=\gamma$ and $d\zeta^1=-\alpha\wedge\beta$.
- [Fiorenza, Schreiber and Stasheff, *Čech cocycles for differential characteristic classes*](https://arxiv.org/pdf/1011.4735v3#page=82), Appendix, Definition 6.3.9 and Proposition A.1, PDF p. 82: the general differentiably good cover theorem. The box calculation above verifies the required smooth intersections for this quotient without using the general existence theorem. For the wedge pairing, see [Paulin, §6.5, Theorem 6.51, pp. 266–267](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=266).
- [Paulin, *Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=284), E.161 B(ii)–(iv), p. 284, and [TD4, Ex. 2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/td4-26.pdf#page=1). TD4 uses the right quotient $H/\Gamma$: the map $(x,y,z)\mapsto(y,x,z)$ reverses multiplication and sends left lattice orbits to right lattice orbits. These are exercises. The assertion of a global section in E.161 B(iii) does not hold for this lattice: it is the projection to the circle, not the principal projection to the two-torus, that has the section above.
