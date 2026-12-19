# Jump relation of the double-layer potential

The double-layer potential of a continuous density on a smooth closed surface is harmonic off the surface, and its limits from the two sides differ from its value on the surface by plus and minus half the density.

**Theorem.** Let $B \subset \mathbb{R}^3$ be a bounded open set whose boundary $S = \partial B$ is a smooth closed surface and whose exterior $\mathbb{R}^3 \setminus \overline{B}$ is connected. Write $n$ for the unit normal on $S$ pointing out of $B$, $ds$ for surface measure on $S$, and $G(r) = 1/(4\pi\|r\|_2)$ for the free-space fundamental solution of $-\Delta$ on $\mathbb{R}^3$, so that

$$
\partial_{n'}G(r - r') = n(r') \cdot \nabla_{r'} G(r - r') = \frac{1}{4\pi}\,\frac{(r - r') \cdot n(r')}{\|r - r'\|_2^3} \qquad (r' \in S,\ r \ne r').
$$

For a continuous density $\mu : S \to \mathbb{R}$, the **double-layer potential**

$$
W\mu(r) = \int_S \partial_{n'}G(r - r')\,\mu(r')\,ds(r') \qquad (r \in \mathbb{R}^3 \setminus S)
$$

is harmonic in $B$ and in $\mathbb{R}^3 \setminus \overline{B}$, and $\|r\|_2\,|W\mu(r)|$ stays bounded and $r \cdot \nabla W\mu(r) \to 0$ as $\|r\|_2 \to \infty$. At every $r \in S$ its limits along the normal from outside ($+$) and from inside ($-$) exist and equal

$$
\lim_{\alpha \to 0^{\pm}} W\mu\bigl(r + \alpha\,n(r)\bigr) = \pm\frac{\mu(r)}{2} + \int_S \partial_{n'}G(r - r')\,\mu(r')\,ds(r'),
$$

where the integral on the right is taken at the point $r$ of $S$ itself. In particular the jump of $W\mu$ across $S$, inside limit minus outside limit, is $-\mu$.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Is Harmonic On](../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md)
- [Harmonicity of the two boundary layers off the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/harmonicity-of-the-two-boundary-layers.md): the value $-1$ of the double layer of the constant density $1$ inside $B$.
- [The Newtonian kernel is harmonic away from the origin](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md): $G(\cdot - r')$ is harmonic off $r'$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): away from $S$ the kernel's derivatives are bounded uniformly in $r'$, so the Laplacian passes under the integral and $W\mu$ is harmonic off $S$.

## Related topics

- [Single and double layers of harmonic boundary data](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/single-and-double-layers-of-harmonic-data.md): the same double-layer kernel $\partial_{\nu_y}\Phi(y - x)$, there with the boundary values of a harmonic function as density.

## Sources

- J. Kybic, M. Clerc, T. Abboud, O. Faugeras, R. Keriven and T. Papadopoulo, "A common formalism for the integral formulations of the forward EEG problem", *IEEE Transactions on Medical Imaging* 24(1) (2005), 12–28, [doi:10.1109/TMI.2004.837363](https://doi.org/10.1109/TMI.2004.837363): Appendix A, equation (37) (the double-layer potential), the paragraph after (37) (harmonicity off the surface and the decay condition for continuous densities) and equation (38) (the limits on both sides); Section II, condition H (the decay condition); first author's copy: [cmp.felk.cvut.cz](https://cmp.felk.cvut.cz/ftp/articles/kybic/Kybic-ieeeTMI2005.pdf).
- J.-C. Nédélec, *Acoustic and Electromagnetic Equations*, Springer, 2001, cited by Kybic et al. for the proofs of the layer-potential limits (not read; unverified).
