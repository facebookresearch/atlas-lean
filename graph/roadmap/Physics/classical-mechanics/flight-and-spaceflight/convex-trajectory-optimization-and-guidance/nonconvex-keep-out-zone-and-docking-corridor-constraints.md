# Keep-out zone, docking corridor, and attitude keep-out cone constraints

Spacecraft proximity operations combine convex line-of-sight docking corridors with two primary nonconvex geometric exclusion constraints: ellipsoidal translational keep-out zones and attitude keep-out cones preventing sensor sun-blinding or thruster plume impingement.

Consider a chaser spacecraft with target-relative position $r \in \mathbb{R}^3$ and body-to-inertial attitude matrix $R \in \mathrm{SO}(3)$ operating near a target spacecraft or orbital station. Three geometric constraints govern safe proximity operations and attitude slews:

1. **Convex line-of-sight (LoS) docking corridor.** Given a unit docking-axis vector $\hat e_{\mathrm{dock}} \in S^2$, corridor half-angle $\gamma \in (0, \pi/2)$, and docking port origin $r_{\mathrm{port}} \in \mathbb{R}^3$, the approach corridor is the convex second-order cone

$$
\mathcal{C}_{\mathrm{LoS}} = \bigl\{r \in \mathbb{R}^3 : \|(I_3 - \hat e_{\mathrm{dock}}\hat e_{\mathrm{dock}}^\top)(r - r_{\mathrm{port}})\|_2 \le \tan\gamma\,\hat e_{\mathrm{dock}}^\top (r - r_{\mathrm{port}})\bigr\},
$$

which automatically enforces $\hat e_{\mathrm{dock}}^\top (r - r_{\mathrm{port}}) \ge 0$.

2. **Nonconvex ellipsoidal keep-out zone (KOZ).** Given a symmetric positive-definite shape matrix $Q \succ 0$ and obstacle center $r_0 \in \mathbb{R}^3$, collision avoidance outside the ellipsoid $\mathcal{E}(r_0, Q) = \{r : (r - r_0)^\top Q (r - r_0) < 1\}$ requires

$$
g_{\mathrm{koz}}(r) = 1 - (r - r_0)^\top Q (r - r_0) \le 0.
$$

Because $g_{\mathrm{koz}}$ is strictly concave, its sublevel set $\{r : g_{\mathrm{koz}}(r) \le 0\}$ is closed and nonconvex.

3. **Nonconvex attitude keep-out cone.** Given a body-fixed sensor boresight or thruster axis $n_b \in S^2$, an inertial forbidden direction $n_s \in S^2$ (e.g., sun, Earth limb, or target solar array), and exclusion half-angle $\theta_{\mathrm{ko}} \in (0, \pi)$, the keep-out cone requires the inertial boresight $R n_b$ to remain at angle at least $\theta_{\mathrm{ko}}$ from $n_s$:

$$
n_s^\top R n_b = n_b^\top R^\top n_s \le \cos\theta_{\mathrm{ko}}.
$$

Its feasible region on $\mathrm{SO}(3)$ is the complement of an open spherical cap on $S^2$ pulled back to $\mathrm{SO}(3)$, which is nonconvex in both $R$ and unit-quaternion coordinates.

## Depends on

- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix.md)

## Proof depends on

- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)

## Sources

- Y. Kim, M. Mesbahi, G. Singh, and F. Y. Hadaegh, *On the convex parameterization of constrained spacecraft reorientation*, IEEE Transactions on Aerospace and Electronic Systems 46(3) (2010), 1097–1109, [doi:10.1109/TAES.2010.5545176](https://doi.org/10.1109/TAES.2010.5545176), Section II (Attitude keep-out cone formulation).
- D. Morgan, S.-J. Chung, and F. Y. Hadaegh, *Model predictive control of swarms of spacecraft using sequential convex programming*, Journal of Guidance, Control, and Dynamics 37(6) (2014), 1725–1740, [doi:10.2514/1.G000218](https://doi.org/10.2514/1.G000218), Section II (Keep-out zones and approach corridors).
