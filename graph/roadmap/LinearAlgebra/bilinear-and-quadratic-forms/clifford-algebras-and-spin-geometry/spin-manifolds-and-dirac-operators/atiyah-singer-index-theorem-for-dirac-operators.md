# Atiyah–Singer index theorem for spin and twisted Dirac operators

On a closed even-dimensional oriented Riemannian spin manifold, the Fredholm index of a twisted chiral Dirac operator equals the integral of the $\hat{A}$-class of the tangent bundle wedged with the Chern character of the twisting bundle, proving in particular that $\hat{A}(M)$ is an integer for every closed spin manifold and vanishes whenever $M$ admits a metric of positive scalar curvature.

Let $(M, g)$ be a compact, oriented, even-dimensional Riemannian spin manifold without boundary ($\dim M = 2m$, $m \ge 1$), let $\Sigma^\pm M$ be the $\pm 1$ eigenbundles of the complex chirality element $\omega_{\mathbb{C}} = i^m e_1 \cdots e_{2m}$ computed with respect to the same orientation used for $\int_M$, and let $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ be a smooth complex Hermitian vector bundle over $M$ with metric-compatible connection $\nabla^E$ and Chern character $\operatorname{ch}(E) = \operatorname{tr}\exp\bigl(\frac{i}{2\pi} F^E\bigr) \in H^{2\bullet}(M; \mathbb{Q})$.

**Theorem (Atiyah–Singer Index Theorem for twisted Dirac operators, 1968).** The analytical Fredholm index of the positive chiral twisted Dirac operator $D_E^+ : \Gamma^\infty(M, \Sigma^+ M \otimes E) \to \Gamma^\infty(M, \Sigma^- M \otimes E)$ equals the topological integral

$$
\operatorname{ind}(D_E^+) = \dim_{\mathbb{C}} \ker(D_E^+) - \dim_{\mathbb{C}} \ker(D_E^-) = \int_M \hat{A}(TM) \wedge \operatorname{ch}(E).
$$

**Corollaries (untwisted case $E = M \times \mathbb{C}$):**

1. **Integrality of $\hat{A}(M)$:** For every closed spin $4k$-manifold $M$, $\hat{A}(M) = \operatorname{ind}(D^+) \in \mathbb{Z}$.
2. **Topological obstruction to positive scalar curvature:** Combined with the Lichnerowicz vanishing theorem, if a closed connected spin manifold $M$ admits a Riemannian metric with $R_{\mathrm{scal}} \ge 0$ not identically zero, then $\hat{A}(M) = 0$.

## Expansion

A proof via the heat-kernel method establishes the following staged components before decomposing into leaf theorem pages:

1. **McKean–Singer supertrace formula:** For every $t > 0$, $\operatorname{ind}(D_E^+) = \operatorname{Str}\bigl(e^{-t D_E^2}\bigr) = \int_M \operatorname{str}\, k_t(x, x)\, d\mathrm{vol}_g(x)$, showing the supertrace of the heat kernel $k_t$ of $D_E^2$ is independent of $t$.
2. **Heat-kernel asymptotic expansion:** Construction of the smooth heat kernel of a generalized Laplacian $D_E^2$ via the Volterra parametrix series and its small-time diagonal asymptotic expansion $k_t(x, x) \sim (4\pi t)^{-m} \sum_{j=0}^\infty t^j a_j(x)$.
3. **Getzler rescaling and Mehler's formula:** Definition of Getzler's filtration on $C\ell(TM) \otimes \operatorname{End}(E)$ rescaling to $\Lambda^\bullet T^*M \otimes \operatorname{End}(E)$, reduction of the $t \to 0^+$ supertrace limit of $D_E^2 = (\nabla^{\Sigma \otimes E})^* \nabla^{\Sigma \otimes E} + \frac{1}{4} R_{\mathrm{scal}} + \mathbf{c}(F^E)$ to the harmonic-oscillator heat kernel, and evaluation via Mehler's formula to obtain the local index density $\bigl[\hat{A}(TM) \wedge \operatorname{ch}(E)\bigr]_{2m}$.

## Depends on

- [Complex spinor bundle and chiral half-spinor splitting](spinor-bundle-and-chirality-splitting.md)
- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Essential self-adjointness, discrete spectrum, and Fredholmness of Dirac operators](dirac-operator-essential-self-adjointness-and-fredholm-theory.md)
- [The A-hat polynomial and A-hat genus from Pontryagin classes](a-hat-genus-from-pontryagin-classes.md)
- [Chern classes via Chern–Weil theory](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Proof depends on

- [Schrödinger–Lichnerowicz formula for the spin Dirac operator](schrodinger-lichnerowicz-formula.md)
- [Lichnerowicz vanishing theorem for harmonic spinors](lichnerowicz-harmonic-spinor-vanishing.md)
- [Essential self-adjointness, discrete spectrum, and Fredholmness of Dirac operators](dirac-operator-essential-self-adjointness-and-fredholm-theory.md)
- [The A-hat polynomial and A-hat genus from Pontryagin classes](a-hat-genus-from-pontryagin-classes.md)
- [Chern classes via Chern–Weil theory](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md)

## Sources

- M. F. Atiyah and I. M. Singer, [*The index of elliptic operators: III*](https://doi.org/10.2307/1970717), Annals of Mathematics 87 (1968), 546–604.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. III (pp. 166–277).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 4 (pp. 139–162; §4.1, Theorem 4.1).
