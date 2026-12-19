# Scalar spectral densities on the two free Dirac energy shells

In units $c=\hbar=1$, let $m>0$. On $L^2(\mathbb R^3;\mathbb C^4)$ let $D$ be the free Dirac Hamiltonian, with Fourier symbol $h(p)=\sum_{j=1}^3p_j\alpha_j+m\beta$ in the Hermitian Hamiltonian convention. Its domain consists of spinors $v$ with $E_p\widehat v(p)\in L^2$, where $E_p=\sqrt{m^2+|p|^2}$ and the Fourier transform is unitary. Set $P_\pm(p)=(I\pm h(p)/E_p)/2$.

For any spinor $v\in L^2$, not necessarily in $D(D)$, its scalar spectral measure for $D$ has Lebesgue density, for almost every $|\lambda|>m$,

$$
\rho_v(\lambda)=|\lambda|\,r\int_{S^2}\left\|P_{\operatorname{sgn}\lambda}(r\omega)\widehat v(r\omega)\right\|^2\,d\omega,\qquad r=\sqrt{\lambda^2-m^2}.
$$

Here $d\omega$ is ordinary area on the unit sphere, not area normalized to one. The measure vanishes in the gap and has no atoms at either threshold. The whole-space spectrum is $(-\infty,-m]\cup[m,\infty)$ and is purely absolutely continuous. The density formula does not assert pointwise traces of an arbitrary $L^2$ representative on a chosen sphere.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the scalar measure of $v$ on a Borel energy set $B$ is $\|P_D(B)v\|^2$.
- [Fourier multiplier on its maximal $L^2$ domain](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md): use unitary Fourier coordinates componentwise, with maximal domain given by square integrability of $h\widehat v$.

## Proof depends on

- [Energy spectrum of the free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md): at each momentum the two orthogonal matrix projections sum to the identity and have rank two; $h=E_pP_+-E_pP_-$ and $\|h w\|=E_p\|w\|$. For an energy set $B$, multiplication by $1_B(E_p)P_+(p)+1_B(-E_p)P_-(p)$ is consequently its spectral projection: these matrices form a projection-valued measure and integrating the real energy coordinate recovers $h$ on its stated maximal domain. Its squared action on $\widehat v$ is the sum of the two projected squared norms restricted to their respective energy sets.
- [Change of variables to spherical coordinates](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md): integrate this identity in polar momentum coordinates $p=r\omega$, with volume $r^2\,dr\,d\omega$. Fubini defines the angular integrals for almost every radius and makes their radial integrals independent of the representative. Momentum zero has zero volume.
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md): on $r>0$ set $\lambda=\pm\sqrt{m^2+r^2}$ according to the branch. The radial volume element becomes $r|\lambda|\,d\lambda$ when integrated with positive orientation in energy. This proves the density and rules out point or singular continuous spectral measures. Outside the two closed bands the matrix inverse $(h-zI)^{-1}$ is uniformly bounded and maps into the maximal domain since $h(h-zI)^{-1}=I+z(h-zI)^{-1}$. Conversely any neighborhood of a band point contains branch energies on a shell of finite positive volume, even at a threshold. The associated projection there is nonzero: the squared norms of its images of the four standard spinors sum pointwise to its trace two. Cutting these spinors down to the shell gives $L^2$ tests. With arbitrarily narrow shells their normalized projections have arbitrarily small residual at that band point, excluding a bounded inverse.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=395), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.4.2, Example 13.4.6, (13.4.7), printed p. 385, states the free continuous spectrum and its thresholds. The shell density and the stronger absolute-continuity assertion here are deductions for the free operator, not assertions about a perturbation.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=125), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.64)–(3.69), printed p. 113, for multiplier measures; §10.2, (10.16)–(10.17), p. 260, for the polar volume factors.
