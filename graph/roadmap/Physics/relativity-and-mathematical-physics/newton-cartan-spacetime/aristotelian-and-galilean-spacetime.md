# Aristotelian and Galilean spacetime

**Definition.** Galilean spacetime is a four-dimensional real affine space with a closed temporal one-form, a degenerate spatial cometric annihilating it and a flat, torsion-free connection compatible with both. Aristotelian spacetime adds a parallel unit timelike vector field, the absolute state of rest.

**Classical spacetime.** A classical spacetime is a quadruple $(M, t_a, h^{ab}, \nabla)$ where $M$ is a smooth, connected four-dimensional manifold and:

1. $t_a$ is a smooth one-form on $M$ that vanishes nowhere and is closed, $\nabla_{[a} t_{b]} = 0$ (equivalently $dt = 0$ for the form $t$); the **temporal metric** is $t_a t_b$;
2. $h^{ab}$ is a smooth symmetric contravariant tensor field which at each point has signature $(0, +, +, +)$, that is, rank $3$ and positive semidefinite, and satisfies $h^{ab} t_b = 0$; this is the **spatial metric** (cometric);
3. $\nabla$ is a torsion-free affine connection on $TM$ with $\nabla_a t_b = 0$ and $\nabla_a h^{bc} = 0$ (for a torsion-free $\nabla$, $\nabla_a t_b = 0$ already implies that $t_a$ is closed).

A tangent vector $X^a$ is **timelike** if $t_a X^a \neq 0$, **future-directed** if $t_a X^a > 0$, and **spacelike** if $t_a X^a = 0$. On spacelike vectors $h^{ab}$ induces a positive-definite inner product: if $X^a = h^{ab}\lambda_b$ and $Y^a = h^{ab}\mu_b$ then $\langle X, Y\rangle = h^{ab}\lambda_a\mu_b$, which does not depend on the choice of $\lambda, \mu$. Because $t_a$ is closed, it is locally $t_a = \nabla_a t$ for an **absolute time** function $t$, whose level sets are the spacelike simultaneity slices; on each slice $h^{ab}$ restricts to the inverse of a Riemannian metric.

**Galilean spacetime.** A classical spacetime is **Galilean** if $M$ is a four-dimensional real affine space and $\nabla$ is its canonical flat connection, so $R^a{}_{bcd} = 0$ and the parallel fields $t_a$ and $h^{ab}$ are constant. There are then affine coordinates $(t, x^1, x^2, x^3)$ in which the connection coefficients vanish, $t_a = \nabla_a t$ and $h^{ab} = \delta^{ij} (\partial_i)^a (\partial_j)^b$ with $i, j \in \{1, 2, 3\}$. The $\nabla$-geodesics with timelike tangent are the unaccelerated (inertial) worldlines, and any two such coordinate systems differ by a Galilean transformation $x' = Rx + vt + c$, $t' = t + s$ with $R \in O(3)$, $v, c \in \mathbb{R}^3$, $s \in \mathbb{R}$. Galilean spacetime has no preferred state of rest: every future-directed parallel timelike field is equally inertial.

**Aristotelian spacetime.** An Aristotelian spacetime is a Galilean spacetime together with a smooth vector field $\xi^a$ such that $t_a \xi^a = 1$ and $\nabla_a \xi^b = 0$. Its integral curves are the worldlines at absolute rest and give the product decomposition $M \cong \mathbb{E}^3 \times \mathbb{R}$, a point of space being an integral curve of $\xi$ and a time being a slice $t = \text{const}$; in adapted Galilean coordinates $\xi = \partial_t$. The coordinate changes preserving all of $(t_a, h^{ab}, \nabla, \xi^a)$ are $x' = Rx + c$, $t' = t + s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. B. Malament, *Topics in the Foundations of General Relativity and Newtonian Gravitation Theory*, Chicago Lectures in Physics, University of Chicago Press, 2012, Chapter 4 (classical spacetimes, temporal and spatial metrics, Galilean spacetime).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §17.1 (the spacetime of Aristotelian physics) and §17.2 (spacetime for Galilean relativity).
