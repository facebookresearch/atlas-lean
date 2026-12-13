# Squared-radius variation for centers in a flat subspace

Let $n\geq 1$ and fix finitely many centers $c_i$ in the copy of $\mathbb R^n$ given by $\mathbb R^n\times\{0\}$ in $\mathbb R^{n+2}$. Fix positive radii $r_i$ and set $r_i(s)=\sqrt{r_i^2+s}$. For $k=n$ or $n+2$, let $U_k(c;s)$ and $I_k(c;s)$ be the $k$-dimensional volumes of the union and the common intersection, respectively, of the closed $k$-balls with centers $c_i$ and radii $r_i(s)$. Take at least one ball.

For $s>0$,

$$
\frac{d}{ds}U_{n+2}(c;s)=\pi U_n(c;s),\qquad
\frac{d}{ds}I_{n+2}(c;s)=\pi I_n(c;s).
$$

It is a common increment of the **squared** radii, not of the radii themselves.

## Expansion

Statement prerequisites:

- [Euclidean volume](../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md) in the flat subspace and in the ambient space.

Proof prerequisites:

Slice the balls at a fixed displacement $y$ in the two orthogonal coordinates. All slices are concentric with their original centers in the flat coordinates, and their squared radii are $r_i^2+s-\|y\|^2$; take the slice of a ball to be empty if its squared radius is negative. Slicing commutes with both union and intersection. Polar integration in the two orthogonal coordinates gives $2\pi\rho\,d\rho$, where $\rho=\|y\|$. With $u=s-\rho^2$, the ambient volume is $\pi$ times the integral of the corresponding flat slice volume up to $u=s$. Its lower limit can be taken below $-\max_i r_i^2$, where all slices are empty. Continuity of the flat volume at $u=s$ gives the derivative.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §4, Lemma 3 (polar slicing), §6, equation (4) (radius parameter), and §7, Lemma 7, pp. 230–231 (both derivatives).
