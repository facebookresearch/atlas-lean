# Xia–Xue resolution of the Painlevé conjecture

Painlevé proved that every singularity of the three-body problem is a collision and conjectured that non-collision singularities exist for more bodies. Xia constructed them for the spatial five-body problem and Xue for the planar four-body problem, so non-collision singularities exist for every number of bodies $N \ge 4$.

Setting: the Newtonian N-body problem with masses $m_i>0$; a non-collision singularity is a maximal solution on $[0,t^*)$ with $t^*< \infty$ along which $\lim_{t\to t^*} q(t)$ does not exist; by von Zeipel's theorem this forces the moment of inertia to tend to infinity, so some bodies escape to infinity in finite time.

**Theorem (Xia 1992; Xue 2020).**

1. (Xia) For the spatial five-body problem in $\mathbb{R}^3$, and more generally for every $N \ge 5$, there exist masses and a nonempty set of initial conditions whose solutions have a non-collision singularity.
2. (Xue) For the planar four-body problem in $\mathbb{R}^2$ there exist masses and a Cantor set of initial conditions whose solutions have a non-collision singularity, all four bodies escaping to infinity in finite time without collision.

Together with Painlevé's theorem for $N = 3$, non-collision singularities exist exactly when $N \ge 4$.

## Depends on

- [von Zeipel's non-collision singularity theorem](von-zeipel-non-collision-singularities.md)
- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Proof depends on

- [von Zeipel's non-collision singularity theorem](von-zeipel-non-collision-singularities.md)

## Expansion

1. Define collision and non-collision singularities and recall the Painlevé and von Zeipel theorems.
2. Describe the configurations: in Xia's construction two tight binaries in parallel planes with a fifth body oscillating along the common axis; in Xue's construction, following Gerver's model, two heavy bodies $Q_1, Q_2$ and two light bodies in the plane: at each stage one light body stays captured near $Q_2$ while the other leaves, winds once around $Q_1$ and returns, the roles switching according to a symbolic sequence.
3. Regularize binary collisions and blow up triple collision (McGehee coordinates) to obtain hyperbolic invariant manifolds of the collision dynamics.
4. Construct the sequence of near-collision passages via transversality and a symbolic or Poincaré-map argument that accelerates the escaping bodies at a geometric rate.
5. Prove convergence of the passage times to a finite $t^*$ and absence of actual collisions, and estimate the set of initial conditions.

## Sources

- Z. Xia, "The existence of noncollision singularities in Newtonian systems", Annals of Mathematics 135 (1992), 411–468, JSTOR stable 2946572.
- J. Xue, "Noncollision singularities in a planar four-body problem", Acta Mathematica 224 (2020), 253–388, doi:10.4310/ACTA.2020.v224.n2.a2.
- R. McGehee, "Von Zeipel's theorem on singularities in celestial mechanics", Expositiones Mathematicae 4 (1986), 335–345.
