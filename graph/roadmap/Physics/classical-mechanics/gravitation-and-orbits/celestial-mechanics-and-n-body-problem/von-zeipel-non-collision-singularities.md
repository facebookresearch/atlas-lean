# von Zeipel's non-collision singularity theorem

A singularity of the Newtonian N-body problem at a finite time is either a collision, where every body tends to a definite limit position, or a non-collision singularity. Von Zeipel's theorem says that the second kind can occur only if the system becomes unbounded: the moment of inertia tends to infinity as the singular time is approached.

Setting: the Newtonian N-body problem in $\mathbb{R}^d$, $d \in \{1,2,3\}$, with masses $m_i>0$, potential $U = \sum_{i< j} Gm_im_j/|q_i - q_j|$ and moment of inertia $I = \sum_i m_i|q_i|^2$; a maximal solution $q(t)$ defined on $[0,t^*)$ with $t^* < \infty$. By Painlevé's theorem, $\min_{i< j}|q_i(t) - q_j(t)| \to 0$ as $t \to t^*$.

**Theorem (von Zeipel 1908).** The limit $\lim_{t\to t^*} q(t)$ exists in $(\mathbb{R}^d)^N$ (a collision singularity) if and only if $I(t)$ stays bounded as $t \to t^*$. Consequently, at a non-collision singularity $I(t) \to +\infty$ as $t \to t^*$.

## Depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Proof depends on

- [Solutions of the Newtonian N-body problem](../../../../Analysis/ordinary-differential-equations/hyperbolic-motions-in-the-n-body-problem/is-nbody-solution.md)

## Expansion

1. Prove Painlevé's theorem: if $t^*< \infty$ then $U(q(t)) \to \infty$, equivalently the minimal mutual distance tends to $0$.
2. Use the Lagrange–Jacobi identity $\ddot I = 2U + 4h$ with energy $h$ to show that $I$ is eventually convex, so $\lim_{t\to t^*} I(t)$ exists in $(0,\infty]$.
3. Assuming $I$ bounded, decompose the bodies into clusters whose mutual distances stay bounded below and prove by induction on $N$ that each cluster has a limit position.
4. Control the velocities within each cluster using energy conservation and integrate to obtain convergence of every $q_i$.
5. Deduce the dichotomy and the statement for non-collision singularities.

## Sources

- H. von Zeipel, "Sur les singularités du problème des n corps", Arkiv för Matematik, Astronomi och Fysik 4 (1908), 1–4. Original statement.
- R. McGehee, "Von Zeipel's theorem on singularities in celestial mechanics", Expositiones Mathematicae 4 (1986), 335–345. Complete proof.
