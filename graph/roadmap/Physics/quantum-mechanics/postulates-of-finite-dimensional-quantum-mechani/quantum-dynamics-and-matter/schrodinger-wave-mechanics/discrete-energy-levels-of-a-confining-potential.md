# Discrete energy levels of a confining potential

Let $d\ge1$ and let $V:\mathbb R^d\to\mathbb R$ be smooth, with $V(x)\to+\infty$ as $|x|\to\infty$. Consider $H=-\tfrac12\Delta+V$ on $L^2(\mathbb R^d)$ in its semibounded form realization: the energy form is $\tfrac12\int|\nabla u|^2+\int V|u|^2$ on those $u\in H^1(\mathbb R^d)$ with $\int V_+|u|^2<\infty$, where $V_+=\max(V,0)$.

The spectrum consists entirely of isolated eigenvalues of finite multiplicity. Listed in increasing order with repetitions allowed, the energy levels tend to $+\infty$. When $d=1$ every eigenspace is one-dimensional. In higher dimensions the levels need not all be simple.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator is the self-adjoint realization, not the differential expression without a domain.
- [Sobolev class `W^{k,p}(U)`](../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): the energy form requires square integrability of the wavefunction and its first weak derivatives, as well as its stated potential-energy condition.

## Proof depends on

- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): shift $V$ by a constant $c$ so that $V+c\ge1$. A bounded shifted-form ball has bounded $H^1$ norm on each spatial ball. Its squared $L^2$ mass outside radius $R$ is at most its shifted energy divided by $\inf_{|x|>R}(V+c)$, which tends to infinity in the denominator. Local compactness and the uniform tail bound give global $L^2$ compactness.
- [Representation of a densely defined closed nonnegative form](../../../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md): the shifted form is densely defined and closed (its norm controls both the gradient and the closed multiplier $\sqrt{V+c}$). If $u=(H+c)^{-1}f$, its shifted energy is $\langle u,f\rangle$, so the resolvent sends the unit ball into a bounded form ball and is compact.
- [Maximum principle for compact self-adjoint operators](../../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-nonzero-eigenvalue-enumeration.md): the shifted resolvent is positive and injective on an infinite-dimensional space. Its nonzero eigenvalues, counted with multiplicity, tend to zero; their reciprocals minus $c$ give all finite spectral values of $H$.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): on the line two eigenfunctions $u,v$ at the same energy solve $u\,^{\prime\prime}=2(V-E)u$ and the same equation for $v$. Their Wronskian is constant by differentiation, and is in $L^1(\mathbb R)$ since the functions and their first derivatives are in $L^2$. Thus it is zero. Uniqueness for the two-component initial-value system forces linear dependence.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=394), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.1 and (13.4.5), printed p. 384, with “discrete” as in Definition 13.4.5(c) on the same page. The example states both discreteness and the dimension-dependent multiplicity assertion; the page takes its smooth real-potential case.
