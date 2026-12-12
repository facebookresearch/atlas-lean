# Lovelock's uniqueness theorem for the Einstein tensor

In four dimensions, the only natural symmetric rank-two tensors that are divergence-free and built locally from a metric and its first and second derivatives are linear combinations of the Einstein tensor and the metric itself. Hence, if such a tensor of the metric alone is set equal to the energy-momentum tensor and is to be divergence-free for every metric, the field equation has the form $\alpha G^{ab} + \Lambda g^{ab} = T^{ab}$; for $\alpha \ne 0$ this is Einstein's equation with a cosmological constant, up to normalization.

Setting: Let $M$ be a smooth manifold of dimension $n = 4$ and fix a signature; "metric" below means a smooth pseudo-Riemannian metric of that signature. A tensor concomitant of order two is a rule assigning to every metric $g$ on $M$ a smooth tensor field $A^{ab}[g]$ such that in every chart the components of $\left(A^{ab}[g]\right)(x)$ are given by a fixed smooth function of $g_{cd}(x)$, $\partial_e g_{cd}(x)$ and $\partial_e \partial_f g_{cd}(x)$, the same in all charts. Write $G^{ab} = R^{ab} - \frac{1}{2} R g^{ab}$ for the Einstein tensor.

**Theorem (Lovelock 1971, 1972).** Let $A^{ab}$ be a tensor concomitant of order two on a four-dimensional manifold such that, for every metric $g$, $A^{ab}[g]$ is symmetric and divergence-free, $\nabla_a A^{ab}[g] = 0$. Then there are constants $\alpha, \Lambda \in \mathbb{R}$ such that

$$A^{ab}[g] = \alpha\, G^{ab} + \Lambda\, g^{ab}$$

for every metric $g$ of the fixed signature; the constants may differ from one signature to another. Consequently, in four dimensions, if the Euler–Lagrange expression $E^{ab} = \delta \mathcal{L}/\delta g_{ab}$ of a diffeomorphism-invariant Lagrangian density $\mathcal{L}$ depending on $g_{ab}$ and finitely many of its derivatives depends only on $g_{ab}$, $\partial g_{ab}$ and $\partial\partial g_{ab}$, then $E^{ab} = \sqrt{|\det g|}\left(\alpha G^{ab} + \Lambda g^{ab}\right)$ for constants $\alpha, \Lambda \in \mathbb{R}$.

## Depends on

- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [The Einstein tensor has zero divergence](../../physical-cosmology/general-relativity-foundations/divergence-of-the-einstein-tensor.md)

## Proof depends on

- [The Einstein tensor has zero divergence](../../physical-cosmology/general-relativity-foundations/divergence-of-the-einstein-tensor.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)

## Expansion

1. Define tensor concomitants of order two and their naturality under diffeomorphisms.
2. Prove the Thomas replacement theorem: such a concomitant is a function of $g_{ab}$ and the Riemann tensor $R_{abcd}$ only, as seen in normal coordinates.
3. Expand the divergence-free condition $\nabla_a A^{ab} = 0$ in terms of derivatives with respect to $\partial\partial g$ and third derivatives of the metric; deduce that $A^{ab}$ is a polynomial in the second derivatives of a specific multilinear, antisymmetrized form.
4. Express the admissible polynomials through generalized Kronecker deltas, obtaining in dimension $n$ the Lovelock tensors $\delta^{a c_1 \dots c_{2k}}_{b d_1 \dots d_{2k}} R^{d_1 d_2}{}_{c_1 c_2} \cdots R^{d_{2k-1} d_{2k}}{}_{c_{2k-1} c_{2k}}$.
5. Use that a generalized Kronecker delta with more than $n$ indices vanishes to show that in $n = 4$ only the terms with $k = 0$ and $k = 1$ survive, giving $g^{ab}$ and $G^{ab}$; in particular the Gauss–Bonnet tensor vanishes identically in four dimensions.
6. Deduce the Lagrangian corollary from the fact that Euler–Lagrange expressions of diffeomorphism-invariant Lagrangians are symmetric and divergence-free.

## Sources

- D. Lovelock, *The Einstein tensor and its generalizations*, Journal of Mathematical Physics **12** (3), 498–501 (1971). doi:10.1063/1.1665613. Classification of symmetric divergence-free concomitants in arbitrary dimension (Lovelock tensors).
- D. Lovelock, *The four-dimensionality of space and the Einstein tensor*, Journal of Mathematical Physics **13** (6), 874–876 (1972). doi:10.1063/1.1666069. The four-dimensional uniqueness of $\alpha G^{ab} + \Lambda g^{ab}$.
