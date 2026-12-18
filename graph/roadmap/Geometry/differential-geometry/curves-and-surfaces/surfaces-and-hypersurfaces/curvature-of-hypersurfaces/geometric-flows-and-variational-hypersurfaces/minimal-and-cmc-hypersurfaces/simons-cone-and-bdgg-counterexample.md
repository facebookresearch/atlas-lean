# The Simons cone in R^8 and the Bombieri–De Giorgi–Giusti Bernstein counterexample

In $\mathbb{R}^8$, the seven-dimensional Simons cone $C_{3,3} = \{(x, y) \in \mathbb{R}^4 \times \mathbb{R}^4 : |x| = |y|\}$ is strictly area-minimizing via a foliation calibration of its complement, proving the sharpness of regularity at dimension $7$ and yielding non-affine entire smooth minimal graphs over $\mathbb{R}^n$ for every $n \ge 8$.

1. (**Area-minimality of the Simons cone in $\mathbb{R}^8$.**) Define the **Simons cone** $C_{3,3} \subset \mathbb{R}^8 = \mathbb{R}^4 \times \mathbb{R}^4$ and its sublevel set $E \subset \mathbb{R}^8$ by

$$C_{3,3} = \bigl\{(x, y) \in \mathbb{R}^4 \times \mathbb{R}^4 : |x| = |y|\bigr\}, \qquad E = \bigl\{(x, y) \in \mathbb{R}^4 \times \mathbb{R}^4 : |x| < |y|\bigr\}.$$

Its link $\Sigma^6 = C_{3,3} \cap S^7(1) = S^3(1/\sqrt{2}) \times S^3(1/\sqrt{2}) \subset S^7(1)$ has principal curvatures $+1, +1, +1, -1, -1, -1$, so $H_\Sigma \equiv 0$ and $|A_\Sigma|^2 \equiv 6 \le \frac{(8 - 3)^2}{4} = \frac{25}{4}$ (escaping Simons's instability threshold for $k \le 7$). Bombieri, De Giorgi, and Giusti (1969) constructed a smooth $\mathrm{O}(4) \times \mathrm{O}(4)$-invariant foliation of $\mathbb{R}^8 \setminus C_{3,3}$ by smooth minimal hypersurfaces asymptotic to $C_{3,3}$; their unit normal vector field $\nu$ has $\operatorname{div}_{\mathbb{R}^8} \nu = 0$ on $\mathbb{R}^8 \setminus \{0\}$ and calibrates $C_{3,3}$, proving that $E$ has locally minimal perimeter in $\mathbb{R}^8$ (so $C_{3,3}$ is an area-minimizing minimal hypercone with an isolated singularity at the origin).

2. (**Failure of Bernstein's theorem for $n \ge 8$.**) For every integer $n \ge 8$, there exists a non-affine entire $C^\infty$ function $u : \mathbb{R}^n \to \mathbb{R}$ solving the minimal surface equation

$$\operatorname{div}\!\left(\frac{\nabla u}{\sqrt{1 + |\nabla u|^2}}\right) = 0 \qquad \text{everywhere on } \mathbb{R}^n.$$

In dimension $n = 8$, Bombieri–De Giorgi–Giusti construct explicit $\mathrm{O}(4) \times \mathrm{O}(4)$-invariant sub- and supersolutions asymptotic to the signed distance function from $C_{3,3}$ to solve the Dirichlet problem on balls $B_R(0) \subset \mathbb{R}^8$ with uniformly controlled gradients and extract a non-affine entire limit as $R \to \infty$; extending independently of the remaining coordinates yields counterexamples for every $n > 8$.

## Depends on

- [Simons's identity, minimal hypercone stability, and Bernstein's theorem up to n = 7](simons-inequality-and-minimal-cones.md)
- [The height equation and Scherk’s graph](../../minimal-surfaces/height-equation.md)

## Proof depends on

- [Simons's identity, minimal hypercone stability, and Bernstein's theorem up to n = 7](simons-inequality-and-minimal-cones.md)
- [The height equation and Scherk’s graph](../../minimal-surfaces/height-equation.md)
- [First and second variation of hypersurface area and the Jacobi operator](../mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)

## Sources

- E. Bombieri, E. De Giorgi, and E. Giusti, [*Minimal cones and the Bernstein problem*](https://doi.org/10.1007/BF01404309), Invent. Math. 7 (1969), 243–268, Theorems A and B.
- E. Giusti, [*Minimal Surfaces and Functions of Bounded Variation*](https://doi.org/10.1007/978-1-4684-9486-0), Monographs in Mathematics 80, Birkhäuser, 1984, Ch. 16, Theorem 16.4, and Ch. 17, Theorem 17.10.
