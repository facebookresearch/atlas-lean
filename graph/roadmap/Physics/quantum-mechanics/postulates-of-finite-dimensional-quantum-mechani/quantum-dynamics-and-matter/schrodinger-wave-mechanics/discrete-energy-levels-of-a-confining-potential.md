# Discrete energy levels of a confining potential

Let $d\ge1$ and let $V:\mathbb R^d\to\mathbb R$ be smooth, with $V(x)\to+\infty$ as $|x|\to\infty$. Consider $H=-\tfrac12\Delta+V$ on $L^2(\mathbb R^d)$ in its semibounded form realization: the energy form is $\tfrac12\int|\nabla u|^2+\int V|u|^2$ on those $u\in H^1(\mathbb R^d)$ with $\int V_+|u|^2<\infty$, where $V_+=\max(V,0)$.

The spectrum consists entirely of isolated eigenvalues of finite multiplicity. Listed in increasing order with repetitions allowed, the energy levels tend to $+\infty$. When $d=1$ every eigenspace is one-dimensional. In higher dimensions the levels need not all be simple.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator is the self-adjoint realization, not the differential expression without a domain.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take $k=1$, $p=2$ on the whole space, componentwise for complex wavefunctions.
- [Spectrum and eigenvalues of a closed operator](../../../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the spectrum of $H$, its eigenvalues, eigenspaces and multiplicities.
- [Representation of a densely defined closed nonnegative form](../../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): $H$ is the self-adjoint operator this theorem attaches to the energy form, after shifting it by a constant to make it nonnegative.

## Proof depends on

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): shift $V$ by a constant $c$ so that $V+c\ge1$. A bounded shifted-form ball has bounded $H^1$ norm on each spatial ball. Its squared $L^2$ mass outside radius $R$ is at most its shifted energy divided by $\inf_{|x|>R}(V+c)$, which tends to infinity in the denominator. Local compactness and the uniform tail bound give global $L^2$ compactness.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): such functions belong to the form domain since the potential is bounded on their supports; take $p=2$.
- [Representation of a densely defined closed nonnegative form](../../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the shifted form is densely defined and closed (its norm controls both the gradient and the closed multiplier $\sqrt{V+c}$). If $u=(H+c)^{-1}f$, its shifted energy is $\langle u,f\rangle$, so the resolvent sends the unit ball into a bounded form ball and is compact.
- [Maximum principle for compact self-adjoint operators](../../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-nonzero-eigenvalue-enumeration.md): the shifted resolvent is positive and injective on an infinite-dimensional space. Its nonzero eigenvalues, counted with multiplicity, tend to zero; their reciprocals minus $c$ give all finite spectral values of $H$.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): use the general interval $H^1$ primitive characterization stated there, after rescaling and taking real and imaginary parts. Apply it locally to the eigenfunction and its weak first derivative; no zero endpoint values are imposed.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): once the form equation gives classical solutions, the constant integrable Wronskian vanishes and uniqueness for the initial state gives linear dependence.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=394), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.1 and (13.4.5), printed p. 384, with “discrete” as in Definition 13.4.5(c) on the same page. Ivrii asserts discreteness and the dimension-dependent multiplicity without giving a proof or local hypotheses on the potential here. This page takes a smooth real potential and its semibounded form realization; the verification in the description is independent.
