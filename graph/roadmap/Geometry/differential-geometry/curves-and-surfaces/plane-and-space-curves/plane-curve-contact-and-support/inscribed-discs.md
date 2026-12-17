# Inscribed discs and curvature bounds in a Jordan region

A bound on how sharply a simple loop bends forces room for a disc somewhere inside, not necessarily at a prescribed boundary point. A *simple smooth loop* here is a smooth regular arc on $[a,b]$, $a<b$, returning to its initial position and otherwise injective on $[a,b)$. Its endpoint tangents need not agree. Write $D$ for the closure of the bounded component of its complement. A smooth *closed curve*, by contrast, is smooth and regular on the parameter circle.

## Expansion

- With $D$ on the left, every closed disc in $D$ tangent at a smooth point $p$ away from the base has centre $p+rN(p)$, where $N(p)$ is the inward unit normal. These discs are nested and the greatest radius is attained and positive. At that radius, strict curvature comparison gives the second-contact criterion.
- Start at a smooth point away from the base. If its incircle is not osculating, use the isolated contact at the starting point and the existence of another contact to choose an arc between consecutive contacts whose interior avoids the base. The midpoint separation uses the fact that reaching the far circular arc and returning would force two further intersections with the other circular arc, giving three common points of distinct circles. Unless the midpoint incircle osculates, take the subarc from the midpoint to the first contact in a direction with another contact. This operation at least halves the length. Iterate on the same parameter interval, which may have the base as an endpoint.
- For arc endpoints $p,q$ and an inscribed disc of radius $r$ centred at $p+rN(p)$, the circle equation gives $1/r=2\langle q-p,N(p)\rangle/|q-p|^2$. Along an infinite nested chain the endpoint parameters converge in arclength to one parameter $s_*$. Taylor expansion along that branch, one-sided at an interval endpoint, makes the quotient converge to $k(s_*)$. Boundedness of $D$ bounds $1/r$ away from zero, so $k(s_*)>0$, the radii converge to $1/k(s_*)$, and the centres converge to $c(s_*)+N(s_*)/k(s_*)$. The limiting closed disc lies in $D$ and osculates the chosen branch. A distinct second contact need not survive, and the two branches at a nonsmooth base need not have the same osculating circle.
- If $|k|\le 1$ on the parameter interval, finite osculation or the one-sided limit gives an inscribed disc of radius at least one. Thus $D$ contains a closed unit disc whose interior lies in the Jordan interior. This is an existence claim, not a continuous enlargement claim for an arbitrary locally trapped disc.
- A smooth regular loop in a closed unit disc has $|k|\ge 1$ somewhere, even if it is not simple. The same bound holds for smooth regular closed curves in a closed strip of width two or a closed triangle of inradius one.
- Suppose two distinct embedded circular arcs of signed curvature $+1$ join $x$ to $y$, have different lengths, and meet only at $x$ and $y$. A smooth regular arc in the closed region they enclose, with both endpoints on the shorter circular arc, has $|k|\ge 1$ somewhere.
- If $F$ is a closed Jordan region with inradius $R>0$, any smooth regular closed plane curve contained in $F$ has $|k|\ge 1/R$ somewhere. The curve need not be simple or equal to $\partial F$.
- If $\partial D$ is a smooth regular simple closed curve with $|k|\le 1$, its interior contains two disjoint open unit discs exactly when $\operatorname{diam}(\partial D)\ge 4$. Equality is included: a round disc of radius two attains it. The closures of the unit discs may touch each other and may meet $\partial D$.

## Depends on

- [Comparing two branches on one side of a tangent](side-of-contact.md)
- [The circle of contact and its radius](offsets-and-centres.md)
- [Inradius as a supremum of radii of inscribed discs](../../../../convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)

## Proof depends on

- [Incircle at a smooth boundary point](incircle-at-a-boundary-point.md)
- [A strict curvature gap forces a second incircle contact](incircle-second-contact.md)
- [The midpoint incircle cannot reach past the selected contact arc](midpoint-incircle-separation.md)
- [A nonosculating midpoint incircle yields a contact arc of length at most half](midpoint-incircle-halving.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–D, pp. 12–13 (parameter conventions); §7C, Exs. 7.5–7.8, pp. 66–67; §7E, Theorem 7.14, Lemma 7.15, Ex. 7.16, pp. 69–71; §7F, Ex. 7.22, pp. 72–73; semisolutions pp. 192–193.
- A. Petrunin and S. Zamora Barrera, [“Moon in a Puddle and the Four-Vertex Theorem”](https://par.nsf.gov/servlets/purl/10421091), *American Mathematical Monthly* 129 (2022), Theorem 1 and key lemma, pp. 476–477 (the nested subarcs and the separation of consecutive contacts).
- B. Ceylan, [*Two moons in a puddle*, v1](https://arxiv.org/pdf/2310.09301v1), Lemma 1 and Theorem 1, pp. 1–2, converse after Fig. 3, p. 3. The criterion is by diameter; the corresponding length-only question is posed as open there.
