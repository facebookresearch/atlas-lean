# Cylinders, covers and ruled families

A cylinder is the set swept by a plane region translated along a line. Covering a set by finitely many cylinders costs the total area of their bases, and a ruled family is a set swept by segments carried by a field of directions over a planar label set.

**Definitions.** Write points of $\mathbb{R}^2$ as $p = (p_1, p_2)$ and of $\mathbb{R}^3$ as $z = (z_1, z_2, z_3)$, both with the Euclidean norm.

- A *cylinder* is a pair of a unit vector $a \in \mathbb{R}^3$, its *axis*, and a *base* $B$ contained in the plane $a^{\perp}$ through the origin. Its *carrier* is $\{b + ta : b \in B,\ t \in \mathbb{R}\}$, and its *area* is the two-dimensional Lebesgue measure of $B$ inside $a^{\perp}$, which is the area of the perpendicular section. The base need not be bounded or measurable unless a result asks for it; the measure of a set that is not measurable is its outer measure, and a base of infinite measure is given area $0$. Every result here uses bounded bases.
- A base is a *parallelogram* if it is $\{c + se + tf : s, t \in [0, 1]\}$ for some $c$ and some linearly independent $e, f$ in $a^{\perp}$, a *triangle* if it is $\{c + se + tf : s, t \ge 0,\ s + t \le 1\}$ for such $e, f$, and *open bounded* if it is open in $a^{\perp}$, bounded and measurable. Parallelograms and triangles are closed and nondegenerate.
- A set $S \subseteq \mathbb{R}^3$ *has a finite cover of cost $A$* by cylinders of a given shape if finitely many cylinders of that shape have $S$ inside the union of their carriers and total area at most $A$. Containment is pointwise: the carriers may overlap, and nothing asks the cylinders to be contained in anything.
- For a *label set* $D \subseteq \mathbb{R}^2$, a *field* $v : \mathbb{R}^2 \to \mathbb{R}^2$ and $L > 0$, the *ruled family*

    $$S(D, v, L) = \{(p_1 + r\,v_1(p),\ p_2 + r\,v_2(p),\ r) : p \in D,\ |r| \le L\}$$

    is swept by the segment of direction $(v_1(p), v_2(p), 1)$ and half-length parameter $L$ over each label $p$, and for $h > 0$ its *physical* form is

    $$S_h(D, v, L) = \{(s,\ p_1 + s\,v_1(p),\ h\,(p_2 + s\,v_2(p))) : p \in D,\ |s| \le L\},$$

    which reorders the coordinates and scales the third by $h$.
- The *weights* are $w(v) = (1 + \lVert v \rVert^2)^{-1/2}$ and, for $h > 0$, $w_h(v) = (1 + v_1^2 + h^2v_2^2)^{-1/2}$; they agree at $h = 1$. An integral $\int_D w(v(p))\,dp$ is against Lebesgue measure on $D$ and is the *projection cost* of the family. The *projection cost* of the physical family $S_h(D, v, L)$ is $h\int_D w_h(v(p))\,dp$.
- The field $v$ is *$C^n$ near $D$* if it is $C^n$ on some open set containing $D$. No regularity of the boundary of $D$ is asked unless a result says so.
- A norm $\lVert Dv(p) \rVert$ of a differential is the *operator norm* of $Dv(p)$ as a linear map of the Euclidean plane, $\sup_{\lVert u \rVert = 1} \lVert Dv(p)u \rVert$.
- The field is *hyperbolic at $p$ with length $L$* if its differential $Dv(p)$ has eigenvalues $\lambda$ and $-\lambda$ with $0 < L\lambda < 1$. In the plane these are all the eigenvalues of $Dv(p)$, so this says that $Dv(p)$ has trace zero and negative determinant with $L\sqrt{-\det Dv(p)} < 1$.
- A *square tile* is a set $c + \rho\,R([-1/2, 1/2]^2)$ for a point $c$, a linear isometry $R$ of the plane and $\rho > 0$: a translated, rotated and scaled closed unit square. The *auxiliary cylinder* of a tile $T$ and a slope $g \in \mathbb{R}^2$ is $\{(s, b + sg) : s \in \mathbb{R},\ b \in T\}$, which is a cylinder carrier whose base is a parallelogram but is written here in label coordinates.
- The *edge-two regular tetrahedron* is $K = \{(x, y, \sqrt2\,t) : 0 \le t \le 1,\ |x| \le 1 - t,\ |y| \le t\}$, the regular tetrahedron of edge $2$ in these coordinates.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI Math, the Comparator challenge [`RuledCovering.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RuledCovering.lean) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`: the definitions `Cylinder`, `IsParallelogram`, `IsTriangle`, `HasFiniteCover`, `ruled`, `physicalRuled`, `weight`, `physicalWeight`, `SmoothNear`, `HyperbolicAt`, `IsSquareTile`, `auxiliaryCylinder` and `tetrahedron`, which this page states in words.
