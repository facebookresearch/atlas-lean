# Straightening an arm and comparing its reach

Throughout, a space arc or chain lies in $\mathbb R^3$. Opening the joints of a planar arm that follows a convex polygon can only increase its reach. In the smooth comparison the matching is by **distance along the two arcs**, not by the positions of their endpoints. A reference arc must follow the convex boundary in order, without going round it more than once. Merely having an image contained in that boundary does not suffice.

## Expansion

- Establish Cauchy's arm comparison: let $p_0,\ldots,p_n$ be the consecutive boundary vertices of a convex plane polygon, closed by $[p_n,p_0]$. If a spatial chain $q_0,\ldots,q_n$ has the same positive corresponding edge lengths and each interior ray angle at $q_i$ is at least the corresponding angle at $p_i$ for $1\le i<n$, then $\|q_n-q_0\|\ge\|p_n-p_0\|$.
- Complete Schur's chord comparison in Schmidt's spatial form. For smooth unit-speed $a,b:[0,L]\to\mathbb R^3$ with $L>0$ and $\kappa_b(s)\le\kappa_a(s)$ for every $s$, prove $\|b(L)-b(0)\|\ge\|a(L)-a(0)\|$ when $a$ follows a convex plane boundary in order without an extra lap. The spatial tangent-angle bound is available; the remaining proof uses a forward tangent of $a$ aligned with its nonzero chord, identifies the planar tangent angles with the intervening bend, and integrates the resulting projection comparison. Retain the counterexample to mere boundary containment: a unit-circle traversal of length $5\pi/2$ has a positive chord, whereas one lap of radius $5/4$ has the same length, lower curvature, and zero chord.
- Give simple smooth unit-speed plane arcs on the same interval with $\kappa_a>\kappa_b>0$ everywhere but $\|a(L)-a(0)\|>\|b(L)-b(0)\|$, showing that simplicity and positive curvature do not replace convex-boundary order.
- Under the bow hypotheses and with both chords nonzero, write $w_i=i(L)-i(0)$, $\alpha_i=\angle(i'(0),w_i)$, and $\beta_i=\angle(i'(L),w_i)$ for $i=a,b$, using angles in $[0,\pi]$. Prove that $\beta_a\le\pi/2$ implies $\alpha_b\le\alpha_a$, and give a counterexample without the terminal-angle restriction.
- Show that the strict chord bound is sharp: for each $0<\theta\le\pi/2$, use smoothings of two equal links whose exterior angle approaches $2\theta$ to obtain arcs with $\Phi\le2\theta$ and chord-to-length ratios tending to $\cos\theta$.
- Construct a smooth regular self-intersecting plane arc with $\Phi<2\pi$. Also give the alternate proof of $\Phi>\pi$ on a returning subarc by inscribing a nondegenerate triangle and treating its traversal as a chain with no bend counted at the closing joint.
- If distinct points $p,q$ divide a unit circle into arcs of lengths $l_-<l_+$, show that the length of a smooth regular spatial connector with curvature at most one lies outside $(l_-,l_+)$. At any length in this interval, the equal-length unit-circle reference arc has a longer chord than $\|p-q\|$.
- Show that a positive-length smooth regular interval loop of curvature at most one has length at least $2\pi$, even if its endpoint directions differ: a shorter equal-length unit-circle arc has a nonzero chord. In the smooth periodic case, also obtain the bound by combining Fenchel's theorem with the curvature bound.
- For a smooth regular closed curve $c$ in the unit ball with $\kappa\le2$, establish $r\le\sin\angle(c,T)$ at every point with $r=\|c\|>0$, where $T$ is the forward unit tangent. In arc-length coordinates, set $H=\|c\times T\|$. On an outward portion use $H^2=r^2-\langle c,T\rangle^2$ to obtain $|H'|\le2rr'$ almost everywhere. At the next stationary radius $m\le1$ one has $H=m$, giving $H\ge r^2+m-m^2\ge r^2$ by integration. Reverse the traversal on inward portions.

## Depends on

- [Unsigned smooth and discrete bending](joints.md)
- [Forward chord bound for space arcs](forward-chord-bound-for-space-arcs.md)

## Proof depends on

- [Bending bounds the angle between two forward tangents](tangent-angle-bounded-by-bend.md)
- [A strict chord bound from total bending](strict-chord-bound-from-bend.md)
- [A returning subarc bends by more than pi](returning-subarc-bend.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3G, pp. 35–39: polygon comparison preceding Lemma 3.19, the smooth comparison, Exercises 3.20–3.24 and 3.26; semisolutions, pp. 189–190. For the alternate inscribed-chain argument for repeated positions see Exercise 4.6, pp. 43, 190.
