# Landweber exact functor theorem

Let $R$ be an even-graded commutative $MU_*$-algebra. At each prime $p$, pull the complex cobordism formal group law back to $R_{(p)}$ and take its $p$-typical coordinate. Write $v_0=p$ and let $v_i$ for $i\geq 1$ be the images in $R_{(p)}$ of the corresponding universal $p$-typical generators. The Landweber condition requires multiplication by $v_n$ on

$$
R_{(p)}/(v_0,\ldots,v_{n-1})
$$

to be injective for every $n\geq 0$; for $n=0$ the ideal is zero.

Under this condition, $X\mapsto MU_*(X)\otimes_{MU_*} R$ is a generalized homology theory. The key is exactness of tensoring on the comodules over the cobordism cooperations that occur in homology. The criterion isolates the quotients associated to the successive height conditions.

## Expansion

- Pass from finitely presented $BP_*BP$-comodules to all homology comodules using filtered colimits.
- Compare the $BP$ and $MU_{(p)}$ comodule calculations, including the change of coefficients to $R_{(p)}$.
- Check exactness prime by prime for $MU$.

## Depends on

- [Generalized homology represented by a spectrum](../stable-homotopy-theory/generalized-homology.md)
- [p-typical formal group laws](p-typical-formal-groups.md)
- [Complex cobordism](complex-cobordism.md)
- [Quillen's theorem on complex cobordism](quillen-theorem.md)

## Proof depends on

- [Geometric structure maps for complex cobordism cooperations](complex-cobordism-cooperations/geometric-structure-maps.md)
- [The Landweber–Novikov theorem on complex cobordism cooperations](complex-cobordism-cooperations/landweber-novikov-theorem.md)
- [Brown–Peterson cooperations](bp-cooperations.md)
- [Landweber filtration theorem](formal-group-law-height-and-strict-isomorphisms/landweber-filtration/filtration-theorem.md)
- [Morava–Landweber invariant prime ideal theorem](formal-group-law-height-and-strict-isomorphisms/landweber-filtration/invariant-prime-ideals.md), for the multiplication sequences.
- [The Tor test for the Landweber filtration quotients](formal-group-law-height-and-strict-isomorphisms/landweber-filtration/tor-test.md)
- [Exactness of left derived functors at the middle term](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/left-derived-functors/left-derived-functors-from-projective-resolution/ldexact-b.md), for extensions of filtration factors.

## Sources

- P. S. Landweber, [“Homological properties of comodules over $MU_*(MU)$ and $BP_*(BP)$”](https://www.jstor.org/stable/2373808), *Amer. J. Math.* **98** (1976), 591–610.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., §4.2, pp. 115–116.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., online revision of April 29, 2026, §4.2, pp. 115–116, and Theorem 4.3.2(c), p. 118, for the filtration, the Tor test and the multiplication sequences.
- Jacob Lurie, [*The Landweber Exact Functor Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture16.pdf), Lecture 16, Theorem 1, for the integral flatness criterion.
- Jacob Lurie, [*Phantom Maps*](https://www.math.ias.edu/~lurie/252xnotes/Lecture17.pdf), Lecture 17, p. 2, opening paragraph before Theorem 6, for the integral topological functor with an even-graded module and the regularity condition at every prime.
