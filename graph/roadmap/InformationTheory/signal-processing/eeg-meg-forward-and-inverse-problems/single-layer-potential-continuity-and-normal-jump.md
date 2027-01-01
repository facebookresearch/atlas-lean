# Continuity of the single-layer potential and the jump of its normal derivative

The single-layer potential of a continuous density on a smooth closed surface is harmonic off the surface and continuous across it, while its normal derivative jumps by the density.

**Theorem.** Let $B \subset \mathbb{R}^3$ be a bounded open set whose boundary $S = \partial B$ is a smooth closed surface and whose exterior $\mathbb{R}^3 \setminus \overline{B}$ is connected. Write $n$ for the unit normal on $S$ pointing out of $B$, $ds$ for surface measure on $S$, and $G(r) = 1/(4\pi\|r\|_2)$ for the free-space fundamental solution of $-\Delta$ on $\mathbb{R}^3$. For a continuous density $\xi : S \to \mathbb{R}$, the **single-layer potential**

$$
u_s(r) = \int_S G(r - r')\,\xi(r')\,ds(r') = \frac{1}{4\pi}\int_S \frac{\xi(r')}{\|r - r'\|_2}\,ds(r')
$$

is harmonic in $B$ and in $\mathbb{R}^3 \setminus \overline{B}$, $\|r\|_2\,|u_s(r)|$ stays bounded and $r \cdot \nabla u_s(r) \to 0$ as $\|r\|_2 \to \infty$, and $u_s$ is continuous on $\mathbb{R}^3$, the integral being taken at the point $r$ itself when $r \in S$. At every $r \in S$, the limits of its normal derivative along the normal from outside ($+$) and from inside ($-$) exist and equal

$$
\lim_{\alpha \to 0^{\pm}} n(r) \cdot \nabla u_s\bigl(r + \alpha\,n(r)\bigr) = \mp\frac{\xi(r)}{2} + \int_S n(r) \cdot \nabla_r G(r - r')\,\xi(r')\,ds(r'),
$$

where $n(r) \cdot \nabla_r G(r - r') = -(r - r') \cdot n(r) / (4\pi\|r - r'\|_2^3)$ and the integral is taken at the point $r$ of $S$ itself. In particular the jump of the normal derivative across $S$, inside limit minus outside limit, is $\xi$.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Is Harmonic On](../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md)
- [The Newtonian kernel is harmonic away from the origin](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md): $G(\cdot - r')$ is harmonic off $r'$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): away from $S$ the kernel's derivatives are bounded uniformly in $r'$, so the Laplacian passes under the integral and $u_s$ is harmonic off $S$.

## Related topics

- [Jump relation of the double-layer potential](double-layer-potential-jump-relation.md): the companion result for the double layer, whose values have the stated jump; for a smooth density its normal derivative has equal traces from the two sides.
- [Single and double layers of harmonic boundary data](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/single-and-double-layers-of-harmonic-data.md): the same single-layer kernel, there with the normal derivative of a harmonic function as density.

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363): Appendix A, equation (36) (the single-layer potential), the paragraph after (37) (harmonicity off the surface and the decay condition for continuous densities) and the paragraph after it (continuity across the surface and the limits of the normal derivative on both sides); Section II, condition H (the decay condition); first author's copy: [cmp.felk.cvut.cz](https://cmp.felk.cvut.cz/ftp/articles/kybic/Kybic-ieeeTMI2005.pdf).
- J.-C. Nédélec, *Acoustic and Electromagnetic Equations*, Springer, 2001, cited by Kybic et al. for the proofs of the layer-potential limits (not read; unverified).
