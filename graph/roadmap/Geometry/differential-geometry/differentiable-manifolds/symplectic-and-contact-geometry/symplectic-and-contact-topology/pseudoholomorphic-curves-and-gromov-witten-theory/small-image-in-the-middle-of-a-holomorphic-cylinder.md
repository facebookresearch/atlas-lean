# Small image in the middle of a $J$-holomorphic cylinder

Let $(X,J)$ be a compact almost complex manifold with a smooth Riemannian metric $g$, not necessarily $J$-invariant. Give the cylinder coordinates $(s,\theta)$ with $\theta\in S^1=\mathbb R/(2\pi\mathbb Z)$ and complex structure $j\partial_s=\partial_\theta$. Use the Dirichlet energy

$$
E_g(u;D)=\frac12\int_D\bigl(|\partial_su|_g^2+|\partial_\theta u|_g^2\bigr)\,ds\,d\theta,
$$

writing $E_g(u)$ for the energy on the entire domain and $\operatorname{diam}_g$ for diameter in the Riemannian distance.

There is a continuous function $\varepsilon:(0,\infty)\to(0,\infty)$ depending only on $(X,J,g)$ such that for every $\delta>0$, $R>0$ and smooth $J$-holomorphic map $u:(-R,R)\times S^1\to X$,

$$
E_g(u)<\varepsilon(\delta)\quad\Longrightarrow\quad
\operatorname{diam}_g u([-R+1,R-1]\times S^1)\le\delta.
$$

For $R<1$ the middle is empty and its image has diameter zero. At $R=1$ it is one circle.

## Depends on

- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md), for the equation $du\circ j=J\circ du$
- [Riemannian manifold (distance equal to path length)](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Riemannian extended distance](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md), for the Dirichlet energy convention, not a symplectic area hypothesis

## Proof depends on

- [Mean-value inequality for $J$-holomorphic curves](mean-value-inequality-for-j-holomorphic-curves.md), for the disk estimate in the tame case
- [Monotonicity lemma for $J$-holomorphic curves](monotonicity-lemma-for-j-holomorphic-curves.md), for the symplectic case of the lower area bound
- [Length of a path in a manifold](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)

## Expansion

Obtain the mean-value and monotonicity estimates for a compact almost complex target using a $J$-invariant auxiliary metric. Compare distances and energies with those for $g$. Control individual interior circles, then estimate the energy needed for the image between two circles to leave a small ball. Keep the threshold continuous in $\delta$ and independent of the cylinder length.

## Sources

- A. Zinger, [*Notes on J-Holomorphic Maps*](https://www.math.stonybrook.edu/~azinger/research/GrConv.pdf), Stony Brook course notes, 10 April 2020, §2.2, p. 12, (2.5)–(2.6) (energy); §4.4, Lemma 4.19 and proof, pp. 36–37 (the uniform middle-image estimate); Propositions 3.12 and 4.1, pp. 19 and 25 (the compatible-metric estimates).
