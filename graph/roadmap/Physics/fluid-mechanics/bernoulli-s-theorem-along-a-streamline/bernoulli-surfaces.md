# Bernoulli surfaces in steady flow

Consider a classical three-dimensional inviscid Euler flow with velocity $u$ satisfying $\partial_t u=0$. Assume $u$ is finite and continuous with finite first spatial derivatives. Write $p$ for pressure and $-\nabla\Omega$ for the body force per unit mass, with single-valued potential $\Omega$. The density $\rho>0$ is either uniform and constant or determined by pressure alone. Take $p$ and $\Omega$ differentiable in space. Write $\omega=\nabla\times u$ for vorticity. For a primitive $H$ satisfying $H'(p)=1/\rho(p)$, put

$$
B=H(p)+\tfrac12|u|^2+\Omega.
$$

At each fixed time the Bernoulli function $B$ satisfies

$$
\nabla B=u\times\omega.
$$

Thus each streamline and each vortex line lies in a level set of $B$. More precisely, $B\circ\gamma$ is constant for every differentiable curve $\gamma$ in the fluid on an interval satisfying $\gamma'=u\circ\gamma$ or $\gamma'=\omega\circ\gamma$ throughout that interval.

## Depends on

- [Euclidean curl](../rotational-fluid-motion/euclidean-curl.md)
- [Euclidean cross product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Orthogonality to the first factor](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-self-cross.md)
- [Orthogonality to the second factor](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-self.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 4 and 6, (2), pp. 3–4; Art. 145, (1), p. 202; Art. 146, pp. 203 and 205, (5)–(6); Art. 165, (1)–(3) and the two scalar identities following (3), pp. 243–244.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF dated 10 June 2026, §2.1.4, (2.9)–(2.10), (2.12)–(2.13), pp. 18–19, and §2.2.1, (2.19), p. 26 and the vortex-line argument on p. 29 (constant density).
