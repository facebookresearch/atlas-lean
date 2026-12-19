# Representation of a piecewise-harmonic function by its jumps across nested surfaces

A function that is harmonic off a family of nested smooth closed surfaces, with the trace and decay assumptions below, equals the sum over the surfaces of the single-layer potential of the jump of its normal derivative minus the double-layer potential of its own jump; on each surface, its limit from either side differs from this sum by half its jump there.

**Theorem.** Let $N \ge 1$ and let $B_1, \dots, B_N \subset \mathbb{R}^3$ be bounded open sets with $\overline{B_{j-1}} \subset B_j$ for $2 \le j \le N$, such that each boundary $S_j = \partial B_j$ is a smooth closed surface and each exterior $\mathbb{R}^3 \setminus \overline{B_j}$ is connected. Write $n$ for the unit normal on $S_j$ pointing out of $B_j$, $ds$ for surface measure, and let the regions be $\Omega_1 = B_1$, $\Omega_j = B_j \setminus \overline{B_{j-1}}$ for $2 \le j \le N$, and $\Omega_{N+1} = \mathbb{R}^3 \setminus \overline{B_N}$. For a function $f$ on $\Omega_1 \cup \dots \cup \Omega_{N+1}$ and $r \in S_j$, write $f^{\pm}(r) = \lim_{\alpha \to 0^{\pm}} f(r + \alpha\,n(r))$ for its limits from outside ($+$) and inside ($-$), and $[f]_j = f^- - f^+$ for its jump across $S_j$. Let $G(r) = 1/(4\pi\|r\|_2)$ be the free-space fundamental solution of $-\Delta$ on $\mathbb{R}^3$ and $\partial_{n'}G(r - r') = n(r') \cdot \nabla_{r'}G(r - r') = (r - r') \cdot n(r') / (4\pi\|r - r'\|_2^3)$.

Let $u : \Omega_1 \cup \dots \cup \Omega_{N+1} \to \mathbb{R}$ be harmonic, such that on each region $\Omega_i$ both $u$ and $\nabla u$ extend continuously to $\overline{\Omega_i}$, and such that $\|r\|_2\,|u(r)|$ stays bounded and $r \cdot \nabla u(r) \to 0$ as $\|r\|_2 \to \infty$. Write $\partial_n u = n \cdot \nabla u$ on each side of each $S_j$. Then:

1. For every $r \in \Omega_1 \cup \dots \cup \Omega_{N+1}$,

    $$
    u(r) = \sum_{j=1}^{N} \int_{S_j} \Bigl( G(r - r')\,[\partial_n u]_j(r') - \partial_{n'}G(r - r')\,[u]_j(r') \Bigr)\,ds(r').
    $$

2. For every $k \in \{1, \dots, N\}$ and every $r \in S_k$,

    $$
    u^{\pm}(r) = \mp\frac{[u]_k(r)}{2} + \sum_{j=1}^{N} \int_{S_j} \Bigl( G(r - r')\,[\partial_n u]_j(r') - \partial_{n'}G(r - r')\,[u]_j(r') \Bigr)\,ds(r'),
    $$

    where the integral over $S_k$ is taken at the point $r$ of $S_k$ itself. In particular, $\tfrac12\bigl(u^-(r) + u^+(r)\bigr)$ equals the sum on the right.

For $N = 1$ there is a single surface $S_1$, with $u$ harmonic inside and outside it.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Is Harmonic On](../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green's second identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md)
- [Green's representation formula with the free-space kernel](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/representation-by-the-free-space-kernel.md): the representation in each bounded region, and in the exterior intersected with a large ball, whose boundary term vanishes in the limit by the decay of $u$ and $G$.
- [Jump relation of the double-layer potential](double-layer-potential-jump-relation.md): the jump of the double-layer term in item 2.
- [Continuity of the single-layer potential and the jump of its normal derivative](single-layer-potential-continuity-and-normal-jump.md): the single-layer term is continuous across each surface, so it contributes no jump in item 2.

## Remarks

The source's claims beyond the statement above. Kybic et al. sketch the proof of item 1 and item 2 for one surface, adding the representations inside and outside it (Appendix A, equations (31)–(34) and Theorem 2), and refer to their references [6] and [7] for a complete proof; they prove the case of two nested surfaces in Proposition 1 of Appendix B, which they say suffices for the general nested model, and state a companion representation of the normal derivative of $u$ (Theorems 1 and 3). They also stress that item 1 determines $u$ everywhere from its two jumps (Section II, after Theorem 1).

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363): Section II, condition H and Theorem 1, equations (7); Appendix A, Theorem 2, equations (35a)–(35b); Appendix B, Proposition 1; first author's copy: [cmp.felk.cvut.cz](https://cmp.felk.cvut.cz/ftp/articles/kybic/Kybic-ieeeTMI2005.pdf).
- A. Gramfort, T. Papadopoulo, E. Olivi and M. Clerc, "OpenMEEG: opensource software for quasistatic bioelectromagnetics", *BioMedical Engineering OnLine* 9 (2010), article 45, [doi:10.1186/1475-925X-9-45](https://doi.org/10.1186/1475-925X-9-45): Appendix, "Green Representation", equations (4)–(5), the average of the two one-sided limits on a surface, for one surface and for nested surfaces (equation (5) as printed places both integrals under one minus sign; the sign of the single-layer term here follows equation (4) and Kybic et al.).
