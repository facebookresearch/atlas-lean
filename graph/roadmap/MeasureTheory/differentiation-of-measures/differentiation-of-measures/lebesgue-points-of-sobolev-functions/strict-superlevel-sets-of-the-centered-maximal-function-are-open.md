# Strict superlevel sets of the centered maximal function are open

**Lemma (Kinnunen, proof of Theorem 4.29).** Let $n\ge 1$ be an integer, let $1<p<\infty$, and let $u$ be real-valued in $W^{1,p}(\mathbb R^n)$. For $x\in\mathbb R^n$ and $r>0$, let $B(x,r)=\{y\in\mathbb R^n:|y-x|<r\}$, where $|y-x|$ is Euclidean distance, and let $|B(x,r)|$ denote its Lebesgue volume. Define $Mu:\mathbb R^n\to[0,\infty]$ by taking the supremum in $[0,\infty]$:

$$
Mu(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|u(y)|\,dy.
$$

For each $\lambda>0$, the set $\{x\in\mathbb R^n:Mu(x)>\lambda\}$ is open.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.4, proof of Theorem 4.29, p. 109](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112), and [§5.1, Definition 5.1, p. 121](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124).
