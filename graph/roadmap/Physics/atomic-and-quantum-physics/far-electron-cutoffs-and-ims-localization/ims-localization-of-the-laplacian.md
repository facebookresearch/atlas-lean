# IMS localization of the Laplacian

Let $\phi_1,\ldots,\phi_m$ be a smooth real square partition on $\mathbb R^n$. For $\psi\in H^2(\mathbb R^n)$,

$$\Delta\psi=\sum_{j=1}^m\left(\phi_j\Delta(\phi_j\psi)+|\nabla\phi_j|^2\psi\right).$$

Here $H^2$ means square integrability of the function and its weak derivatives through order two (componentwise for a complex function). The identity is local in the weak derivatives. The gradient term has a plus sign for $\Delta$, hence a minus sign when the kinetic operator is $-\Delta$.

## Depends on

- [Real cutoffs with sum of squares one](real-cutoffs-with-sum-of-squares-one.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak Laplacian on a set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md): use the distributional Laplacian on $\mathbb R^n$, componentwise for complex functions.

## Proof depends on

- [Derivative cancellations for a square partition](derivative-cancellations-for-a-square-partition.md)
- [Multi-index Leibniz rule for a smooth compactly supported factor](../../../Analysis/distributions/distributional-derivatives/higher-order-sobolev-differentiation/multi-index-leibniz-rule-for-a-smooth-compactly-supported-factor.md): for the weak second derivatives of $\phi_j\psi$ after a cutoff, componentwise.
- [Smooth partitions of unity subordinate to a finite open cover](../../../Analysis/distributions/test-function-partition-of-unity.md): for a cutoff equal to one on the support of a test function.
- [Second-order Leibniz rule](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-pderiv-mul.md): expand the repeated coordinate derivative of each cutoff times a smooth function, componentwise.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): sum the coordinate second derivatives; use the real and imaginary parts for a complex test function.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=291), AMS Graduate Studies in Mathematics 157, §11.2, Lemma 11.3 (IMS localization formula), (11.12)–(11.13), p. 279.
