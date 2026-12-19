# Straightening an arm and comparing its reach

Throughout, a space arc or chain lies in $\mathbb R^3$. Opening the joints of a planar arm that follows a convex polygon can only increase its reach. In the smooth comparison the matching is by **distance along the two arcs**, not by the positions of their endpoints. A reference arc must follow the convex boundary in order, without going round it more than once. Merely having an image contained in that boundary does not suffice.

## Expansion

- Let $p_0,\ldots,p_n$ be consecutive vertices in boundary order of a convex plane polygon, with the segment from $p_n$ to $p_0$ as closing side. For a spatial chain $q_0,\ldots,q_n$ with the same positive length for each corresponding edge, suppose every interior angle between the rays to the previous and next vertex is at least its counterpart at $p_i$. Then $\|q_n-q_0\|\ge\|p_n-p_0\|$ (Cauchy's arm comparison).
- Let $a,b:[0,L]\to\mathbb R^3$ be smooth unit-speed arcs, $L>0$. Suppose $a$ traces a subarc of the boundary of a convex plane region once, in boundary order, and $\kappa_b(s)\le\kappa_a(s)$ for every $s$. Then $\|b(L)-b(0)\|\ge\|a(L)-a(0)\|$ (Schur's comparison in Schmidt's spatial form). With an extra lap this can fail: $5\pi/2$ of travel around a unit circle has positive chord, while one full lap of radius $5/4$ has the same length, lower curvature and zero chord.
- Convex-boundary order cannot be replaced even by simplicity and positive curvature everywhere: there exist simple smooth unit-speed plane arcs on the same interval with $\kappa_a>\kappa_b>0$ everywhere but **larger** endpoint separation for $a$.
- In the smooth comparison with nonzero chords write $w_i=i(L)-i(0)$ for $i=a,b$ and take $\alpha_i=\angle(i'(0),w_i)$ and $\beta_i=\angle(i'(L),w_i)$. If $\beta_a\le\pi/2$, then $\alpha_b\le\alpha_a$. Without that terminal restriction there are counterexamples even under the other bow hypotheses.
- For a compact smooth regular space arc of length $L>0$ and $0<\theta\le\pi/2$, $\Phi\le2\theta$ implies endpoint separation strictly greater than $L\cos\theta$. Project the velocity along a tangent at a parameter splitting the bend in half. The factor is an infimum: smoothings of two equal links meeting at exterior angle approaching $2\theta$ give chord-to-length ratios approaching $\cos\theta$.
- A repeated position at two different times of a smooth regular interval arc forces $\Phi>\pi$, by the preceding estimate on the returning subarc. There are smooth self-intersecting plane arcs with $\Phi<2\pi$. Inscribing a triangle on the returning subarc gives another proof of the same obstruction.
- If distinct points $p,q$ split a unit circle into arcs of unequal lengths $l_-<l_+$, a smooth regular space connector of curvature at most one has length outside $(l_-,l_+)$. At any intermediate length a unit-circle reference would have a strictly longer chord than $\|p-q\|$.
- A smooth regular interval loop of positive length and curvature at most one has length at least $2\pi$, even if its endpoint directions differ. A shorter unit-circle arc of the same length would have positive chord. This includes the smooth periodic case, where integrating the curvature bound and applying Fenchel also suffices.
- Let $c$ be a smooth regular closed curve contained in the unit ball about zero with $\kappa\le2$. Wherever $r=\|c\|>0$, one has $r\le\sin\angle(c,T)$, where $T$ is the forward unit tangent. For example, write $H=\|c\times T\|$. Along an outward unit-speed portion $|H'|\le2rr'$ almost everywhere, by differentiating $H^2=r^2-\langle c,T\rangle^2$. At the next stationary radius $m\le1$ one has $H=m$; integration gives $H\ge r^2+m-m^2\ge r^2$. Reverse the traversal on an inward portion.

## Depends on

- [Unsigned smooth and discrete bending](joints.md)
- [Forward chord bound for space arcs](forward-chord-bound-for-space-arcs.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3G, pp. 35–39: polygon comparison preceding Lemma 3.19, the smooth comparison, Exercises 3.20–3.24 and 3.26; semisolutions, pp. 189–190. For the alternate inscribed-chain argument for repeated positions see Exercise 4.6, pp. 43, 190.
