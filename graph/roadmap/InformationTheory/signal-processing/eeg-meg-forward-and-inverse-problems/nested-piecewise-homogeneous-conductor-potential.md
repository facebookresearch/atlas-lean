# Potential of a nested piecewise-homogeneous volume conductor

In a head made of nested compartments of constant conductivity, the quasistatic electric potential solves a Poisson equation in each compartment, coupled across the interfaces by continuity of the potential and of the normal current density, with no current leaving through the outer surface.

**Definition.** Let $N \ge 1$ and let $B_1, \dots, B_N \subset \mathbb{R}^3$ be bounded open sets with $\overline{B_{j-1}} \subset B_j$ for $2 \le j \le N$, such that each boundary $S_j = \partial B_j$ is a smooth closed surface and each exterior $\mathbb{R}^3 \setminus \overline{B_j}$ is connected. Write $n$ for the unit normal on $S_j$ pointing out of $B_j$. The compartments are $\Omega_1 = B_1$ and $\Omega_j = B_j \setminus \overline{B_{j-1}}$ for $2 \le j \le N$, and the exterior is $\Omega_{N+1} = \mathbb{R}^3 \setminus \overline{B_N}$; each compartment is assumed connected. Each compartment $\Omega_i$ ($i \le N$) has a constant conductivity $\sigma_i > 0$, and $\sigma_{N+1} = 0$. For $r \in S_j$ and a function $f$ defined on both sides of $S_j$ near $r$, write $f^{\pm}(r) = \lim_{\alpha \to 0^{\pm}} f(r + \alpha\,n(r))$ for its limits from outside ($+$) and inside ($-$), and $[f]_j = f^- - f^+$. Let $J^p : \mathbb{R}^3 \to \mathbb{R}^3$ be a smooth primary current density whose support is a compact subset of $\Omega_1 \cup \dots \cup \Omega_N$, so that no source lies on any $S_j$.

A **potential of the nested piecewise-homogeneous conductor** driven by $J^p$ is a function $V : \Omega_1 \cup \dots \cup \Omega_N \to \mathbb{R}$ such that, on each compartment $\Omega_i$ ($i \le N$), $V$ is twice continuously differentiable and $V$ and $\nabla V$ extend continuously to $\overline{\Omega_i}$, and such that, with $\partial_n V = n \cdot \nabla V$,

$$
\sigma_i\,\Delta V = \nabla \cdot J^p \quad \text{in } \Omega_i \quad (1 \le i \le N),
$$

$$
[V]_j = 0 \quad \text{and} \quad \sigma_j\,(\partial_n V)^- = \sigma_{j+1}\,(\partial_n V)^+ \quad \text{on } S_j \quad (1 \le j \le N - 1),
$$

$$
(\partial_n V)^- = 0 \quad \text{on } S_N.
$$

On each inner surface $S_j$ ($j < N$) the two one-sided limits of $V$ agree, and on the outer surface $S_N$ only the inside limit is defined; in both cases this boundary value is written $V(r)$ for $r \in S_j$. For $N = 1$ the head is one homogeneous compartment, and only the Poisson equation and the outer condition remain. The smoothness of the surfaces and of $J^p$, the regularity asked of $V$, and defining $V$ on the head only are this definition's choices: Kybic et al. take regular interfaces (Section II), allow dipole sources (Section III-A) and leave the regularity of $V$ open.

## Depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md): the model this definition specializes to a piecewise-constant conductivity.
- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Divergence](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Kybic et al. write these conditions as equations (2)–(4) of Section I-C. They also extend $V$ to the exterior $\Omega_{N+1}$ as a harmonic function continuous across $S_N$, and require it to vanish at infinity (condition H, Sections II and III). They explain the two interface conditions as continuity of the potential and of the normal current density $\sigma\,\partial_n V$, both coming from the divergence-form equation $\nabla \cdot (\sigma \nabla V) = \nabla \cdot J^p$ on $\mathbb{R}^3$ (equation (1) of Section I-A) read on the interfaces (Section I-C), and they assume that no source lies in $\Omega_{N+1}$ or on any $S_j$ (Section III-B).

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363): Section I-A (nested model, Fig. 1), Section I-B (one-sided limits and jumps) and Section I-C, equations (2)–(4); first author's copy: [cmp.felk.cvut.cz](https://cmp.felk.cvut.cz/ftp/articles/kybic/Kybic-ieeeTMI2005.pdf).
