# Dimensional dichotomy for the higher-dimensional Bernstein problem

An entire $C^2$ solution of the minimal surface equation on $\mathbb{R}^n$ is necessarily affine linear for every dimension $n \le 7$, whereas non-affine entire minimal graphs exist on $\mathbb{R}^n$ for every dimension $n \ge 8$.

Consider the minimal surface equation $\operatorname{div}(\nabla u / \sqrt{1 + |\nabla u|^2}) = 0$ for $u \in C^2(\mathbb{R}^n)$:

1. (**Rigidity for $n \le 7$.**) For every integer $1 \le n \le 7$, every entire $C^2$ solution $u : \mathbb{R}^n \to \mathbb{R}$ is an affine linear function (Bernstein for $n = 2$ with Fleming's cone-reduction proof, De Giorgi for $n = 3$, Almgren for $n = 4$, and Simons for $n \le 7$).
2. (**Counterexamples for $n \ge 8$.**) For every integer $n \ge 8$, there exists a non-affine entire $C^\infty$ solution $u : \mathbb{R}^n \to \mathbb{R}$ of the minimal surface equation (Bombieri–De Giorgi–Giusti).

## Depends on

- [The height equation and Scherk’s graph](../height-equation.md)
- [Bernstein's theorem for minimal graphs in three-space](bernstein-theorem-in-r3.md)
- [Monotonicity formula for minimal submanifolds in Euclidean space](monotonicity-formula-for-minimal-submanifolds.md)
- [Gradient of a scalar function](../../../../../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md), for $\nabla u$ in the minimal surface equation.

## Proof depends on

- [Bernstein's theorem for minimal graphs in three-space](bernstein-theorem-in-r3.md)
- [Monotonicity formula for minimal submanifolds in Euclidean space](monotonicity-formula-for-minimal-submanifolds.md)
- [Second variation of area and stability of minimal surfaces](second-variation-of-area-and-stability.md)
- [Regularity under linear precomposition](../../../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/regularity-under-linear-precomposition.md), for smoothness of the extension by unused coordinates.
- [The chain rule for gradients](../../../../../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-comp.md), for the gradient of the extended height.

## Expansion

A complete expansion splits cleanly into two major pipelines:

1. **Positive range ($n \le 7$):** De Giorgi's reduction from non-affine entire minimal graphs over $\mathbb{R}^n$ to non-flat area-minimizing hypercones in $\mathbb{R}^n$ (via tangent cones at infinity from the monotonicity formula), followed by Simons's stability inequality on $S^{k-1}$ proving that no non-flat stable minimal hypercone smooth away from the origin exists in $\mathbb{R}^k$ for $k \le 7$ (combined with Federer dimension reduction).
2. **Negative range ($n \ge 8$):** Construction of the Simons cone $C_{3,3} = \{(x, y) \in \mathbb{R}^4 \times \mathbb{R}^4 : |x| = |y|\}$ in $\mathbb{R}^8$, proof that $C_{3,3}$ is area-minimizing via a calibration/foliation by smooth minimal hypersurfaces asymptotic to $C_{3,3}$, and separate construction via sub- and supersolutions of a non-affine entire minimal graph over $\mathbb{R}^8$ (extending trivially to all $n \ge 8$).

## Sources

- J. Simons, [*Minimal varieties in Riemannian manifolds*](https://doi.org/10.2307/1970556), Ann. of Math. (2) 88 (1968), 62–105.
- E. Bombieri, E. De Giorgi, and E. Giusti, [*Minimal cones and the Bernstein problem*](https://doi.org/10.1007/BF01404309), Invent. Math. 7 (1969), 243–268.
- E. Giusti, [*Minimal Surfaces and Functions of Bounded Variation*](https://doi.org/10.1007/978-1-4684-9486-0), Birkhäuser, 1984, Ch. 17, Theorems 17.8 and 17.10.
