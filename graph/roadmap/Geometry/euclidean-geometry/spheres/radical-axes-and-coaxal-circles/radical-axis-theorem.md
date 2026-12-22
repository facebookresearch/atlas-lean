# Radical axis theorem

Let $\omega_1$ and $\omega_2$ be circles in the Euclidean plane $\mathbb{R}^2$ with distinct centers $O_1 \ne O_2$ and radii $r_1, r_2 > 0$, and put $d = |O_1 O_2|$. Write $\Pi_\omega(X) = |XO|^2 - r^2$ for the power of a point $X$ with respect to the circle $\omega$ with center $O$ and radius $r$ (Mathlib's [`EuclideanGeometry.Sphere.power`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L224 "EuclideanGeometry.Sphere.power")). Then the set

$$L = \{X \in \mathbb{R}^2 : \Pi_{\omega_1}(X) = \Pi_{\omega_2}(X)\},$$

the *radical axis* of $\omega_1$ and $\omega_2$, is the line perpendicular to $O_1 O_2$ through the point

$$O_1 + \frac{d^2 + r_1^2 - r_2^2}{2 d^2}\,(O_2 - O_1).$$

Every common point of $\omega_1$ and $\omega_2$ lies on $L$; in particular, if the circles meet in two distinct points $X \ne Y$, then $L$ is the line $XY$.

Concentric circles are excluded: for $O_1 = O_2$ the set $L$ is empty or the whole plane. The proof is the computation $\Pi_{\omega_1}(X) - \Pi_{\omega_2}(X) = 2\langle X, O_2 - O_1 \rangle + |O_1|^2 - |O_2|^2 - r_1^2 + r_2^2$, an affine function of $X$ with nonzero linear part.

More generally, let $\omega_1$ and $\omega_2$ be [spheres with signed radii](../spheres-with-a-centre-and-radius/centre-and-signed-radius.md) in a real inner product space, still with $O_1 \ne O_2$. A point $X$ has equal powers with respect to the two spheres if and only if it lies in the [affine subspace](radical-axis.md) through the [point displayed above](radical-axis-point.md) perpendicular to $O_2 - O_1$.

## Sources

- ATLAS, [*The radical axis of two circles*](https://github.com/facebookresearch/atlas-lean/blob/4497b78bf11adb497ec0dad9a6d54d29cfabe5df/library/MathlibExt/Geometry/Euclidean/RadicalAxis.lean#L108-L156) (equal powers, common points, concentric spheres and the common chord).
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 6.2.
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §45, pp. 31–32 (the equal-power locus of two non-concentric circles is the line perpendicular to the line of centers at signed distances $(d^2 + r_1^2 - r_2^2)/(2d)$ and $(d^2 + r_2^2 - r_1^2)/(2d)$ from the centers, the common chord when the circles meet).
- Y. Zhao, *Power of a point*, Trinity Training 2011, Trinity College, Cambridge, <https://yufeizhao.com/olympiad/power_of_a_point.pdf>, Section on the radical axis.
- *Radical axis*, Wikipedia, https://en.wikipedia.org/wiki/Radical_axis, sections "Properties" and "Special positions".
