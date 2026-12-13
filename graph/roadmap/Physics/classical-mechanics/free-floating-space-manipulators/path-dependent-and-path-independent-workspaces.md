# Path-independent and path-dependent workspaces of free-floating manipulators

Because dynamic singularities depend on the path-dependent base attitude $R_0$, the reachable workspace of a zero-momentum free-floating manipulator partitions into the Path-Independent Workspace (PIW), guaranteed singularity-free along every joint path, and the Path-Dependent Workspace (PDW).

Consider a zero-momentum ($P_0 = 0$, $L_O = 0$) free-floating space manipulator whose system center of mass is fixed at the inertial origin $r_g = 0$. Let $\mathcal{W}_{\mathrm{reach}} \subset \mathbb{R}^3$ denote the set of all inertial end-effector positions $r_e(R_0, \theta)$ attainable for some $(R_0, \theta) \in \mathrm{SO}(3) \times \mathcal{Q}_m$, and let $\mathcal{S}_{\mathrm{dyn}} = \{(R_0, \theta) \in \mathrm{SO}(3) \times \mathcal{Q}_m : \operatorname{rank} J^*(R_0, \theta) < \min(6, n)\}$ denote the set of dynamically singular configurations.

Because $\mathrm{SO}(3)$ acts by rotation about the fixed system center of mass $r_g = 0$, both $\mathcal{W}_{\mathrm{reach}}$ and the radial projection of $\mathcal{S}_{\mathrm{dyn}}$ are spherically symmetric around $r_g = 0$. Define the **dynamic-singularity radial shell**

$$
\mathcal{W}_{\mathrm{sing}} = \bigl\{r_e(R_0, \theta) \in \mathbb{R}^3 : (R_0, \theta) \in \mathcal{S}_{\mathrm{dyn}}\bigr\} \subseteq \mathcal{W}_{\mathrm{reach}}.
$$

The reachable workspace partitions into two disjoint regions (Papadopoulos & Dubowsky):

1. **Path-Independent Workspace (PIW):**

$$
\mathrm{PIW} = \mathcal{W}_{\mathrm{reach}} \setminus \mathcal{W}_{\mathrm{sing}},
$$

consisting of all reachable inertial positions $p$ that cannot coincide with any dynamic singularity for any base attitude $R_0 \in \mathrm{SO}(3)$ and joint configuration $\theta \in \mathcal{Q}_m$. Every point in the connected component of $\mathrm{PIW}$ containing the initial end-effector position can be reached along any path inside $\mathrm{PIW}$ without encountering a dynamic singularity.

2. **Path-Dependent Workspace (PDW):**

$$
\mathrm{PDW} = \mathcal{W}_{\mathrm{sing}} \subseteq \mathcal{W}_{\mathrm{reach}},
$$

consisting of reachable points $p$ that admit dynamically singular configurations for some base attitudes $R_0$: whether $p \in \mathrm{PDW}$ can be reached without hitting a dynamic singularity depends on the joint path history (which determines $R_0$ via nonholonomic holonomy).

## Depends on

- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)
- [Dynamic singularities versus kinematic singularities of free-floating space manipulators](dynamic-singularities-versus-kinematic-singularities.md)

## Proof depends on

- [Dynamic singularities versus kinematic singularities of free-floating space manipulators](dynamic-singularities-versus-kinematic-singularities.md)

## Sources

- E. Papadopoulos and S. Dubowsky, *Dynamic singularities in free-floating space manipulators*, ASME Journal of Dynamic Systems, Measurement, and Control 115(1) (1993), 44–52, [doi:10.1115/1.2897406](https://doi.org/10.1115/1.2897406), Section 4 (Path-Independent and Path-Dependent Workspaces).
- E. Papadopoulos and S. Dubowsky, *On the nature of control algorithms for free-floating space manipulators*, IEEE Transactions on Robotics and Automation 7(6) (1991), 750–758, [doi:10.1109/70.105384](https://doi.org/10.1109/70.105384), Section III.
