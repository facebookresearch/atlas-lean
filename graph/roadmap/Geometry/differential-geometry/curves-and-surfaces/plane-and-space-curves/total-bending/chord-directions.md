# Seeing an arc from its chord or from a point

For these arcs in $\mathbb R^3$, the forward chord gives **one** direction against which to measure both endpoint tangents. Looking instead from a fixed point gives a changing direction along the entire traversal. In both cases bending limits the angular change, but the endpoint correction for an interval need not cancel.

## Expansion

- For a compact regular smooth arc from $p$ to $q\ne p$, let $w=(q-p)/\|q-p\|$ and let $u,v$ be its initial and terminal forward unit tangents. Then $\Phi\ge\angle(u,w)+\angle(v,w)$. Closing by the segment from $q$ back to $p$ adds the supplements of these angles, not the angles themselves.
- With distinct $p,q$ and arbitrary unit vectors $u,v$ fixed in $\mathbb R^3$, the infimum of $\Phi$ over smooth regular arcs realising these endpoints and forward directions is exactly that sum. Sharpness asks for a curve within each prescribed $\varepsilon>0$ of the bound, not for a minimiser.
- For a compact smooth regular arc $c$ avoiding $o$, set $U=(c-o)/\|c-o\|$, $\alpha=\angle(U,T)$, where $T$ is its forward unit tangent. The length travelled by the viewing direction satisfies $L(U)\le\Phi+\alpha_{\rm initial}-\alpha_{\rm final}$, and $L(U)<\Phi+\pi$. These are bounds on radial projection **from a point off the trace**, not on projection to a plane. At unit speed $\|U'\|=\sin\alpha/\|c-o\|$ and $\|U'\|+\alpha'\le\kappa$ almost everywhere. For equality in the $+\pi$ bound one would need equality almost everywhere and endpoint angles $\pi,0$; then $y=\pi-\alpha$ satisfies $y'\le y/\min\|c-o\|$, so it cannot increase from zero.
- For a regular smooth closed traversal avoiding $o$, its viewing direction has length at most $\Phi$: the terminal radial and tangent directions match their initial values. For a second proof of the closed lower bound, note that the trace is not collinear: a continuous regular velocity confined to a line cannot change sign there and still close. If every chord lay in the trace, the trace would be convex and contain the filled triangle of three noncollinear positions. Its projection to that triangle's plane is a finite-length path and has area zero. Thus some chord has an interior point $o$ off the trace. Viewed from $o$, the traversal goes between opposite directions and back, travelling at least $2\pi$.

## Depends on

- [Closed bending, with the seam counted](closed-traversals.md)
- [Length from speed on a compact arc](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3E, Exercise 3.13 and the following paragraph, p. 32; radial-angle calculation, p. 188. For endpoint directions see §4B, Lemma 4.2 and Exercise 4.3, p. 42, and the near-minimising construction on p. 190.
