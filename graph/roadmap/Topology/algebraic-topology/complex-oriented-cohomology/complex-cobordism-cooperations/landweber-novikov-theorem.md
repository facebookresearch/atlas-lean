# The Landweber–Novikov theorem on complex cobordism cooperations

Let $A=\pi_*MU$, $\Gamma=\pi_*(MU\wedge MU)$ and let $\theta:L\to A$
be the map from the Lazard ring classifying the formal group law of the
universal complex orientation $x$. Write $W=L[B_1,B_2,\ldots]$ for the
ring representing strict isomorphisms, with $|B_i|=2i$. For $i\geq 1$,
let $b_i\in\Gamma_{2i}$ be the polynomial generator obtained from the
$MU$-homology class dual to $x^{i+1}$.

Write $\eta_L:A\to\Gamma$ for the left unit induced by putting the
unit of $MU$ in the second factor. The map $\Theta:W\to\Gamma$ defined by

$$
\Theta|_L=\eta_L\circ\theta,\qquad \Theta(B_i)=b_i
$$

gives, together with $\theta$, an isomorphism of graded Hopf algebroids

$$
(L,W)\xrightarrow{\ (\theta,\Theta)\ }(A,\Gamma).
$$

Thus the left and right units for complex cobordism record the source
and target of the universal strict change of coordinate. Its series is
$T+\sum_{i\geq 1}b_iT^{i+1}$. Under the comparison, multiplication of
$MU$ represents the identity, insertion of the middle unit represents
composition, and the twist represents inversion.

## Depends on

- [Complex cobordism](../complex-cobordism.md)
- [Formal group law of a complex orientation](../orientation-formal-group-law.md)
- [Lazard ring](../lazard-ring.md)
- [Polynomial generators for the homology of complex cobordism](polynomial-generators.md)
- [Geometric structure maps for complex cobordism cooperations](geometric-structure-maps.md)
- [The groupoid of formal group laws and strict isomorphisms](strict-isomorphism-groupoid.md)

## Proof depends on

- [Quillen's theorem on complex cobordism](../quillen-theorem.md), for the isomorphism on coefficient rings.
- [The two orientations of the smash square of complex cobordism](two-orientations.md), for compatibility with the right unit.

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., revision of 29 April 2026, Theorem 4.1.6 (p. 105), the comparison map and Theorem 4.1.11 (pp. 107–108), Proposition 2.2.8 and the maps preceding it (p. 51), and Theorem A2.1.16 (pp. 346–347).
