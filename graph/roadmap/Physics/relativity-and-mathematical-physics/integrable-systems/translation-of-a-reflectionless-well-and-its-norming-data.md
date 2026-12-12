# Translating a reflectionless well changes its norming constant but not its scattering coefficients

Fix $\kappa>0$. For each $h\in\mathbb R$ put $V_h(x)=-2\kappa^2\operatorname{sech}^2(\kappa(x-h))$ and $H_h=-\partial_x^2+V_h$ on $H^2(\mathbb R)\subset L^2(\mathbb R)$. At real $k\ne0$, normalize the scattering solution by $v(k,x)\sim e^{ikx}$ on the left, in the sense that the difference tends to zero. On the right write $v=A_h(k)e^{ikx}+B_h(k)e^{-ikx}+o(1)$. Then

$$
A_h(k)=\frac{ik-\kappa}{ik+\kappa},\qquad B_h(k)=0,\qquad \sigma_{\mathrm p}(H_h)=\{-\kappa^2\}.
$$

The eigenvalue is simple. Thus neither these two scattering coefficients nor the bound-state energies distinguish the translated wells. By contrast, the bound state normalized by $f_+(x,i\kappa)\sim e^{-\kappa x}$ at $+\infty$ (ratio tending to one) has right norming constant $\|f_+(\cdot,i\kappa)\|_2^{-2}=2\kappa e^{2\kappa h}$. This constant determines the center once $\kappa$ is known.

## Depends on

- [Jost solutions and scattering data for 1D Schrödinger operators](jost-solutions-and-scattering-data-for-1d-schrodinger.md): the right norming constant uses the eigenfunction normalized at positive infinity, not an arbitrary unit eigenvector; the convention for the left-normalized travelling wave is specified separately above.

## Proof depends on

- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md): put $W=\kappa\tanh(\kappa(x-h))$, $D=\partial_x+W$, $D^*=-\partial_x+W$ on $H^1(\mathbb R)$. The adjoint formula follows by integration by parts for the derivative and addition of the bounded real multiplier. Since $W,W^{\prime}$ are bounded, both product domains are $H^2$. The identity $W^{\prime}=\kappa^2-W^2$ gives $D^*D=H_h+\kappa^2$ and $DD^*=-\partial_x^2+\kappa^2$. The kernel of $D$ is precisely the span of $\operatorname{sech}(\kappa(x-h))$, which is in $H^2$. If $H_h\psi=E\psi$ and $D\psi\ne0$, then $D^*D\psi=(E+\kappa^2)\psi$ belongs to $D(D)$, so $D\psi$ is in $D(DD^*)$ and is a free Laplacian eigenvector with eigenvalue $E$. This is impossible: its Fourier transform would be supported on the null set $\{p:p^2=E\}$.
- [Inverse scattering transform and N-soliton solutions of KdV](inverse-scattering-transform-and-n-soliton-kdv.md): the static one-soliton profile suggests this family, but the two coefficients can be checked without solving an inverse problem. Apply the differential expression $D^*$ to $e^{ikx}$ to get $(W-ik)e^{ikx}$, a classical solution at energy $k^2$ by the product identities, used here as differential identities rather than operations on an $L^2$ plane wave. Divide by $-\kappa-ik$ to normalize on the left. On the right $W\to\kappa$, yielding exactly $A_h,B_h$. For the right-normalized bound state use $f_+(x,i\kappa)=e^{-\kappa h}\operatorname{sech}(\kappa(x-h))/2$. The integral of its squared modulus is $e^{-2\kappa h}/(2\kappa)$, using the derivative of $\tanh$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=399), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.5.2, (13.5.4)–(13.5.13), printed pp. 389–390, for the left normalization, right coefficients, and the uniqueness assertion after (13.5.13). The translated-well example above is a counterexample to uniqueness from just those coefficients and bound-state energies, not a result stated in the book.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), AMS Graduate Studies in Mathematics 157 (2014), §8.4, Theorem 8.6, printed p. 214, for the factorization principle relating the nonzero eigenspaces of the two adjoint products.
