# Sobolev norm bound for the centered maximal function

**Theorem (Kinnunen, Theorem 5.4, estimate (5.5)).** Let $n\ge 1$ be an integer, let $1<p<\infty$, and let $u$ be real-valued in $W^{1,p}(\mathbb R^n)$. For $x\in\mathbb R^n$ and $r>0$, let $B(x,r)=\{y\in\mathbb R^n:|y-x|<r\}$, where $|y-x|$ is Euclidean distance, and let $|B(x,r)|$ denote its Lebesgue volume. Define $Mu:\mathbb R^n\to[0,\infty]$ by taking the supremum in $[0,\infty]$:

$$
Mu(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)|\,dy.
$$

Then $Mu$ is finite Lebesgue-almost everywhere, and any real-valued representative that agrees with it Lebesgue-almost everywhere belongs to $W^{1,p}(\mathbb R^n)$. Writing $\|Mu\|_{W^{1,p}(\mathbb R^n)}$ for the norm of this Sobolev element, there is a constant $C=C(n,p)$, independent of $u$, such that

$$
\|Mu\|_{W^{1,p}(\mathbb R^n)}\le C\|u\|_{W^{1,p}(\mathbb R^n)}.
$$

For $w\in W^{1,p}(\mathbb R^n)$, the Sobolev norm used here is

$$
\|w\|_{W^{1,p}(\mathbb R^n)}^p=\|w\|_{L^p(\mathbb R^n)}^p+\sum_{j=1}^n\|\partial_j w\|_{L^p(\mathbb R^n)}^p,
$$

where $L^p$ is taken with respect to Lebesgue measure and $\partial_j w$ is the $j$th weak partial derivative.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.1, Theorem 5.4 and estimate (5.5), p. 123](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126); [§5.1, Definition 5.1, p. 121](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124) for the maximal function and [§3.6, proof of Theorem 3.44, step (1), p. 85](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=88) for the coordinate Sobolev norm.
