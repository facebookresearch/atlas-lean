# Translating a reflectionless well changes its norming constant but not its scattering coefficients

Fix $\kappa>0$. For each $h\in\mathbb R$ put $V_h(x)=-2\kappa^2\operatorname{sech}^2(\kappa(x-h))$ and $H_h=-\partial_x^2+V_h$ on $H^2(\mathbb R)\subset L^2(\mathbb R)$. At real $k\ne0$, normalize the scattering solution $v(k,\cdot)$ of $-v''+V_hv=k^2v$ by $v(k,x)\sim e^{ikx}$ on the left, in the sense that the difference tends to zero. On the right write $v=A_h(k)e^{ikx}+B_h(k)e^{-ikx}+o(1)$. Then, with $\sigma_{\mathrm p}(H_h)$ the set of eigenvalues of $H_h$,

$$
A_h(k)=\frac{ik-\kappa}{ik+\kappa},\qquad B_h(k)=0,\qquad \sigma_{\mathrm p}(H_h)=\{-\kappa^2\}.
$$

The eigenvalue is simple. Thus neither these two scattering coefficients nor the bound-state energies distinguish the translated wells. By contrast, the bound state normalized by $f_+(x,i\kappa)\sim e^{-\kappa x}$ at $+\infty$ (ratio tending to one) has right norming constant $\|f_+(\cdot,i\kappa)\|_2^{-2}=2\kappa e^{2\kappa h}$. This constant determines the center once $\kappa$ is known.

## Depends on

- [Jost solutions and scattering data for 1D Schrödinger operators](jost-solutions-and-scattering-data-for-1d-schrodinger.md): the right norming constant uses the eigenfunction normalized at positive infinity, not an arbitrary unit eigenvector; the convention for the left-normalized travelling wave is specified separately above.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $L^2(\mathbb R)$ for Lebesgue measure and its norm $\|\cdot\|_2$.
- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../../Analysis/function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md): the domain $H^2(\mathbb R)$, the case $s=2$, $n=1$.
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): $-\partial_x^2$ acts on $H^2(\mathbb R)$ through weak derivatives.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=399), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.5.2, (13.5.4)–(13.5.6), printed pp. 389–390, for the stationary equation, the left normalization and the two right-hand coefficients. The main result is derived here.
