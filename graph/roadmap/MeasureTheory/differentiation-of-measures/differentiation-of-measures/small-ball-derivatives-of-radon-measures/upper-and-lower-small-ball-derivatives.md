# Upper and lower small-ball derivatives

Let $\mu$ and $\nu$ be positive Radon measures on $\mathbb R^n$. Write $C(x,r)=\{y\in\mathbb R^n:|y-x|\le r\}$ for the closed ball of radius $r>0$. If $\mu(C(x,r))>0$ for every $r>0$, put

$$
\underline D_\mu\nu(x)=\liminf_{r\downarrow0}\frac{\nu(C(x,r))}{\mu(C(x,r))},\qquad
\overline D_\mu\nu(x)=\limsup_{r\downarrow0}\frac{\nu(C(x,r))}{\mu(C(x,r))}.
$$

If even one such ball has zero $\mu$-mass, set **both** derivatives equal to $+\infty$, regardless of its $\nu$-mass. The derivative $D_\mu\nu(x)$ is defined only when the lower and upper derivatives agree at a finite value; it is their common value.

## Depends on

- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md)

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100); the proof of [Lemma 4.16, p. 98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101) specifies that the balls are closed.
