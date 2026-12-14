# Entropy estimate from cutoffs on collapsed balls

Let $M$ be a nonempty closed $n$-dimensional manifold, $n\ge 2$, and let $g(t)$ be a smooth solution of Hamilton's Ricci flow on $[0,T)$, where $0<T\le\infty$. For each positive integer $k$, let $t_k\in[0,T)$, $p_k\in M$, $r_k>0$, and

$$
B_k=B_{g(t_k)}(p_k,r_k)
=\{x\in M:d_{g(t_k)}(x,p_k)<r_k\},
$$

where $d_{g(t_k)}$ is Riemannian distance. Suppose that the [Riemann curvature tensor](../../curvature-of-riemannian-manifolds/riemann-curvature.md) satisfies

$$
|\operatorname{Rm}(g(t_k))|_{g(t_k)}(x)\le r_k^{-2}
\quad\text{for every }x\in B_k,
$$

and that the Riemannian volumes satisfy

$$
\lim_{k\to\infty}r_k^{-n}\operatorname{Vol}_{g(t_k)}(B_k)=0.
$$

Fix a nonincreasing Lipschitz function $\phi:[0,\infty)\to[0,1]$ such that $\phi=1$ on $[0,1/2]$, $\phi=0$ on $[1,\infty)$, and $|\phi'|\le10$ almost everywhere on $[1/2,1]$. Define $c_k\in\mathbb R$ and the nonnegative Lipschitz function $\Phi_k$ by

$$
e^{c_k}
=(4\pi r_k^2)^{-n/2}
\int_M\phi^2\!\left(\frac{d_{g(t_k)}(x,p_k)}{r_k}\right)dV_{g(t_k)},
\qquad
\Phi_k(x)=e^{-c_k/2}
\phi\!\left(\frac{d_{g(t_k)}(x,p_k)}{r_k}\right).
$$

Then

$$
(4\pi r_k^2)^{-n/2}\int_M\Phi_k^2\,dV_{g(t_k)}=1,
\qquad
e^{c_k}\le(4\pi r_k^2)^{-n/2}\operatorname{Vol}_{g(t_k)}(B_k),
\qquad c_k\longrightarrow-\infty.
$$

There is a constant $C$, depending only on $n$ and the fixed function $\phi$, such that

$$
\mu(g(t_k),r_k^2)
\le\mathcal W_\Phi(g(t_k),\Phi_k,r_k^2)
\le C+c_k
\quad\text{for every }k.
$$

Here $\mathcal W_\Phi$ is the entropy expression for nonnegative densities, with its convention at zeros, and $\mu$ is Perelman's infimal entropy over normalized smooth functions. Consequently

$$
\mu(g(t_k),r_k^2)\longrightarrow-\infty.
$$

## Depends on

- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Perelman's infimal entropy](perelman-infimal-entropy.md)
- [Perelman's W-entropy in nonnegative density variables](perelman-w-entropy-nonnegative-densities.md)

## Proof depends on

- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Bishop–Gromov relative volume comparison theorem](../../riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)
- The positive approximation and Lipschitz smoothing steps in Kleiner–Lott §13, proof of Theorem 13.3.
- The scalar-curvature and Ricci-curvature bounds and radial cutoff estimates used in that proof.

## Expansion

Give separate results for the positive approximation and smoothing steps that permit use of the nonnegative Lipschitz cutoff in the smooth variational problem. Give separate results for the curvature bounds and radial estimates used in Kleiner–Lott §13. The cutoff itself is not a globally smooth admissible function $f=-2\log\Phi_k$.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, radial cutoff argument in the proof of Theorem 13.3.
