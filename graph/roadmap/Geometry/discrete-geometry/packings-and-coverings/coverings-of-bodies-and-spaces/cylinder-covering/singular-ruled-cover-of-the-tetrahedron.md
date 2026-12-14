# A singular ruled cover of the regular tetrahedron of total area below √2/2

Sweeping two singular ruled families over a truncated label domain, and closing the two tips with triangular cylinders, covers the regular tetrahedron of edge two with total perpendicular-base area strictly below $\sqrt2/2$.

Here $p$ is a real exponent and $(u, v)$ are coordinates of a label, unrelated to the label point $p$ and the field $v$ of the [definitions](ruled-families-and-cylinder-covers.md). Fix $1 < p < (\sqrt{51} - 5)/2$ and $1 < \gamma < 1/(2 - p)$, write $H = \sqrt2$ and, for $c > 0$, $d = c^{\gamma}$. In label coordinates $b = (u, v)$ put

$$F_p(b) = \left(\tfrac14 (2v)^{p-1}\left[p + (2 - p)(u/v)^2\right],\ (2v)^{p-2}u\right), \qquad Q_p(u) = u^2\left[\tfrac{p}{4} + (2 - p)u^2\right],$$

$$D_c = \left\{(u, v) : d \le v \le 2,\ |u| \le v,\ v \le \tfrac12 + c^2Q_p(u) + c^{5/2}\right\},$$

and let $I_c = H\int_{D_c} w_H(c\,F_p(b))\,db$ be the projection cost of the scaled field over $D_c$ and

$$B_p = \left(\tfrac12\right)^4\frac{2p^2 + 10p - 13}{30p}.$$

**Theorem.** With those parameters, $B_p < 0$, and as $c \downarrow 0$

$$2I_c + 8Hd^2 = \frac{H}{2} + 2HB_pc^2 + o(c^2).$$

Moreover, for all sufficiently small $c > 0$ there are two finite families of parallelogram cylinders and two triangular cylinders such that: the first family covers the [physical ruled family](ruled-families-and-cylinder-covers.md) $S_H(D_c, cF_p, 1)$; the second covers the set of points $(u - csF_{p,1}(b),\ s,\ H(1 - v + csF_{p,2}(b)))$ for $b = (u, v) \in D_c$ and $|s| \le 1$; the carriers of the two triangular cylinders are exactly the *tips*

$$\{(x, y, Ht) : 0 \le t \le 2d,\ |y| \le t\} \quad\text{and}\quad \{(x, y, H(1 - s)) : 0 \le s \le 2d,\ |x| \le s\},$$

with $x$ unrestricted in the first and $y$ in the second; the carriers of all these cylinders together cover the [edge-two regular tetrahedron](ruled-families-and-cylinder-covers.md) $K$; and their total area is strictly below $H/2$.

The [page on the explicit triangular cover](triangular-cover-below-half-minimum-shadow.md) states that $H$ is the smallest area of an orthogonal projection of $K$, so the last clause puts this cover strictly below half that minimum. The asymptotic line and the covering clause are separate conclusions: the covering families are not asked to be the ones whose cost the asymptotic line measures.

## Depends on

- [Cylinders, covers and ruled families](ruled-families-and-cylinder-covers.md)

## Proof depends on

- [Physical hyperbolic ruled families have finite parallelogram covers at their projection cost](physical-hyperbolic-ruled-approximation.md)

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the clause `SingularStatement` of `OAI.RuledApproximation.fullMain`, with the definitions `singularField`, `ceilingPolynomial`, `singularDomain`, `singularLower`, `singularUpper`, `lowerTip`, `upperTip`, `singularCost`, `singularCoefficient` and `tetrahedron`, which this page states. The repository proves that theorem in [`Main.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Main.lean) at the same commit, this clause by `singular` in [`Singular.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/RuledCovering/Singular.lean), which applies the physical hyperbolic cover to the scaled singular field and to its reflection; its Comparator configuration [`RuledCovering.json`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.json) names `OAI.RuledApproximation.fullMain` as the solution of the challenge and permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. The solution's Lean sources, `Main.lean` and the modules under `lean/OAI/Geometry/RuledCovering` that it imports, carry no `sorry`; the `sorry` in the challenge file is its statement placeholder (read 12 December 2026).
