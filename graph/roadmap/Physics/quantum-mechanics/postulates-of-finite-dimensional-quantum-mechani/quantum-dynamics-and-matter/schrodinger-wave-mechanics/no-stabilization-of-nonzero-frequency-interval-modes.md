# Nonzero frequencies prevent stabilization of interval Schrödinger flow

Consider $u_t=ik u_{xx}$ on $0<x<L$, where $k,L>0$. At each end impose a separated homogeneous real Dirichlet, Neumann, or Robin condition, fixed in time. Let $(X_n)$ be an orthonormal basis of spatial eigenfunctions for these conditions, with $-X_n''=\lambda_n X_n$ and $\lambda_n\in\mathbb R$. If the initial vector has $L^2$ expansion $g=\sum_n a_nX_n$, its Schrödinger evolution has the expansion

$$u(\cdot,t)=\sum_n a_n e^{-ik\lambda_n t}X_n\qquad(t\in\mathbb R).$$

The phases preserve the coefficient magnitudes in both time directions. If $a_n\ne0$ for any $\lambda_n\ne0$, the wavefunction has no limit in $L^2(0,L)$ as $t\to+\infty$. Data supported on zero modes remain fixed. This concerns the complex wavefunction, not its probability density or its ray modulo a constant phase.

## Depends on

- [Bounded diagonal operator on a Hilbert basis](../../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator.md): the expansion specifies an operator on the Hilbert basis of spatial modes at each fixed time.
- [Time derivative at fixed position](time-partial.md): the evolution differentiates in time with the spatial point held fixed, first on individual classical separated modes.
- [Spectral theorem for regular Sturm–Liouville problems](../../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md): the case $p=r=1$, $q=0$ on $[0,L]$ gives the eigenpairs $(\lambda_n,X_n)$ and the orthonormal basis of spatial eigenfunctions.

## Proof depends on

- [Fundamental matrix of a linear system](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the time factor satisfies $\dot T=-ik\lambda_n T$. Its real and imaginary parts form a constant real two-dimensional linear system; the exponential phase has the specified initial value and solves this system uniquely.
- [Coordinates of a diagonal operator](../../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/repr-diagonal-operator-apply.md): each coefficient of the evolved vector is its initial coefficient times the phase of that mode.
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): norm convergence would imply convergence of every coefficient paired with a fixed unit eigenfunction. A nonzero rotating coefficient has opposite values at times separated by half its period.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=223), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.1)–(6.2.9), pp. 213–214, and Remark 6.2.1(a),(b), p. 214. Ivrii gives the separated phases and observes two-sided well-posedness and the lack of stabilization. The $L^2$ formulation, the nonzero-frequency hypothesis and the stationary zero-mode exception are ours and are proved above.
