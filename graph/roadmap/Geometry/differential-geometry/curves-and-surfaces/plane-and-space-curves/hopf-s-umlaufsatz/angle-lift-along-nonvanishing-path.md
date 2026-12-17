# Angle lift along a nonvanishing planar path

Let $a<b$ be real numbers and let $p:[a,b]\to\mathbb R^2\setminus\{0\}$ be $C^1$, with one-sided derivatives at the endpoints. Choose $\theta_a\in\mathbb R$ with $(\cos\theta_a,\sin\theta_a)=p(a)/\lVert p(a)\rVert$. Using the angle form $\alpha$, define

$$\theta(t)=\theta_a+\int_a^t\alpha_{p(s)}(p'(s))\,ds\qquad(a\le t\le b).$$

Then $\theta$ is a $C^1$ angle lift of the direction of $p$: for every $t\in[a,b]$, $(\cos\theta(t),\sin\theta(t))=p(t)/\lVert p(t)\rVert$.

## Depends on

- [Euclidean plane for the Umlaufsatz](plane.md)
- [Velocity of a plane curve](velocity.md)
- [Angle form on the punctured plane](punctured-plane-angle-form.md)

## Proof depends on

None.

## Sources

- Reyer Sjamaar, Manifolds and Differential Forms, Cornell University course notes, revised edition (2017), §4.3, Theorem 4.13, pp. 56–57. https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=62 — Sjamaar states the theorem for smooth paths. The proof on pp. 56–57 uses only first derivatives of the normalized path and the fundamental theorem of calculus, so the same argument gives a $C^1$ lift for a $C^1$ path.
