# Gamma-convergence of 3D non-Euclidean elasticity to Kirchhoff plate theory

As thickness $h \downarrow 0$, the rescaled three-dimensional non-Euclidean elastic energy $h^{-2} \mathcal{E}^h$ $\Gamma$-converges in the strong $W^{1,2}$ topology to the two-dimensional Kirchhoff bending functional restricted to $W^{2,2}$ isometric immersions of the target metric $\bar a$.

**Theorem (Lewicka–Pakzad; Friesecke–James–Müller).** Let $\omega \subset \mathbb{R}^2$ be a bounded connected open set with Lipschitz boundary, let $\Omega_h = \omega \times (-h/2, h/2)$ ($h > 0$), and consider a smooth three-dimensional target metric $\bar g(x', x_3) = \operatorname{diag}(\bar a(x'), 1)$ where $\bar a \in C^\infty(\overline{\omega}; \operatorname{Sym}^+_2(\mathbb{R}))$. Let

$$
\mathcal{E}^h[y] = \frac{1}{h} \int_{\Omega_h} W\bigl(\nabla y(x)\, \bar g(x)^{-1/2}\bigr)\, \sqrt{\det \bar g(x)}\, dx
$$

be the thickness-rescaled non-Euclidean elastic energy, with $W$ frame-indifferent ($W(RF) = W(F)$ for $R \in \mathrm{SO}(3)$), $W = 0$ on $\mathrm{SO}(3)$, $W \ge c_0 \operatorname{dist}^2(\cdot, \mathrm{SO}(3))$ ($c_0 > 0$) and $W$ of class $C^2$ near $\mathrm{SO}(3)$. Let $Q_2^{\mathrm{red}}(G) = \min_{c \in \mathbb{R}^3} D^2 W(I)[G + c \otimes e_3 + e_3 \otimes c]$ be the tangent-plane quadratic form obtained by minimizing $D^2 W(I)$ over transverse strains, and pull it back to $\bar a$ via $Q_2^{\bar a}(M) = Q_2^{\mathrm{red}}(\bar a^{-1/2} M \bar a^{-1/2})$. Define the set of $W^{2,2}$ isometric immersions

$$
\mathcal{A}_{\bar a} = \bigl\{ u \in W^{2,2}(\omega; \mathbb{R}^3) : (\nabla u)^{\mathsf{T}} \nabla u = \bar a \text{ a.e. in } \omega \bigr\}.
$$

**1. (Compactness.)** Any sequence $y^h \in W^{1,2}(\Omega_h; \mathbb{R}^3)$ with $\sup_h h^{-2} \mathcal{E}^h[y^h] < \infty$ admits (after subtracting constant translations) a subsequence converging in $W^{1,2}$ (in rescaled coordinates) to a limit $u \in \mathcal{A}_{\bar a}$.

**2. ($\Gamma$-limit.)** When $\mathcal{A}_{\bar a} \neq \emptyset$, the sequence $h^{-2} \mathcal{E}^h$ $\Gamma$-converges as $h \downarrow 0$ to the Kirchhoff bending functional

$$
\mathcal{I}_{\bar a}[u] = \begin{cases} \dfrac{1}{24} \displaystyle\int_\omega Q_2^{\bar a}(\mathrm{II}_u)\, \sqrt{\det \bar a}\, dx & \text{if } u \in \mathcal{A}_{\bar a}, \\[8pt] +\infty & \text{otherwise,} \end{cases}
$$

where $\mathrm{II}_u$ is the second fundamental form of the isometric immersion $u$.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Non-Euclidean Koiter stretching-and-bending plate functional](non-euclidean-plate-stretching-bending-functional.md)

## Proof depends on


- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Non-Euclidean Koiter stretching-and-bending plate functional](non-euclidean-plate-stretching-bending-functional.md)
- [Gauss Theorema Egregium obstruction to flat stress-free embeddings](gauss-theorema-egregium-obstruction-to-stress-free-embedding.md)
- [Reduction of metric rigidity to Euclidean rigidity on a transformed domain](frozen-metric-rigidity-reduction.md)
- [Sobolev matrix-field approximation of thin-plate gradients](thin-plate-gradient-approximation.md)
- [Affine thickness dependence of the tangential strain columns](affine-tangential-plate-strain.md)
- [Linear last-column minimizer for the reduced bending form](one-column-bending-relaxation.md)

## Expansion

1. **Quantitative geometric rigidity.** Supply the Friesecke–James–Müller Euclidean estimate on bounded connected Lipschitz domains and justify a uniform constant on the transformed plate cylinders after rescaling, or use a patch covering for which that uniformity can be established. The frozen-metric reduction assumes the Euclidean estimate; the thin-plate approximation assumes the uniform version on its patches.
2. **Thin-plate approximation and compactness.** Under the uniform rigidity hypothesis, the matrix-field lemma gives an $H^1$ approximant on the midsurface using cylinders, not cubes. Derive the distance estimate to the metric well, project to obtain measurable rotations, and prove the strong rescaled convergence and the isometric-immersion property. A rotation-valued approximant with controlled $H^1$ norm is a stronger statement not supplied by this construction.
3. **Lower bound.** Derive the convergence hypotheses of the affine strain identity from the bending-scale energy bound. Use the first two strain columns, whose slope is determined by the derivative of the unit normal, to identify the tangential bending block; no affine formula for the third column is asserted. Justify the truncated Taylor expansion, weak lower semicontinuity, transverse minimization, and thickness integration giving the factor $1/24$ and the full liminf inequality.
4. **Recovery sequence.** Use the last-column minimizer to choose the quadratic through-thickness corrector. Establish the Sobolev truncation of the immersion and its normal, control the energy on the exceptional midsurface set of area $o(h^2)$, and show that the resulting Kirchhoff–Love lifts converge strongly and attain the bending energy. The source does not require density of smooth isometric immersions.

For both energy bounds, check the target's hypotheses against the source's: frame indifference and zero energy on the metric well, which the source requires and which do not follow from coercivity and $C^2$ regularity, are assumed in the statement. For the weighted energy, identify the corresponding inhomogeneous density $W_{x'}(F)=\sqrt{\det\bar g(x')}\,W(F\bar g(x')^{-1/2})$ and verify the induced reduced quadratic form.

## Sources


- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", *ESAIM: Control, Optimisation and Calculus of Variations* 17 (2011), 1158–1173, Theorem 1.1 and Section 3, [doi:10.1051/cocv/2010039](https://doi.org/10.1051/cocv/2010039).
- G. Friesecke, R. D. James, and S. Müller, "A theorem on geometric rigidity and the derivation of nonlinear plate theory from three-dimensional elasticity", *Communications on Pure and Applied Mathematics* 55 (2002), 1461–1506, Theorem 3.1 and Theorem 6.1, [doi:10.1002/cpa.10048](https://doi.org/10.1002/cpa.10048).
- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 1158–1173, doi:10.1051/cocv/2010039; arXiv:0907.1857v1, Sections 4–7.

