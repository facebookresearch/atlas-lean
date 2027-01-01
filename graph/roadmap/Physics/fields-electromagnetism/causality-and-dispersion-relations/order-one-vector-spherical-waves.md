# Order-one vector spherical waves

Use spherical coordinates $r>0$, $0<\theta<\pi$, $0\le\phi<2\pi$ with polar axis $z$. List vector components in the orthonormal frame of increasing $r,\theta,\phi$. For an integer degree $n\ge1$ put $L_n=n(n+1)$ and, with $P_n$ the ordinary Legendre polynomial, set

$$
p_n(\theta)=\sin\theta\,P_n'(\cos\theta),\qquad
\pi_n(\theta)=p_n(\theta)/\sin\theta,\qquad \tau_n(\theta)=p_n'(\theta).
$$

This order-one convention omits the Condon–Shortley phase. The two azimuthal factors are $f_e(\phi)=\cos\phi$ and $f_o(\phi)=\sin\phi$.

For a nonzero complex argument $u$, let $j_n,y_n$ be the spherical Bessel and Neumann functions. Use $z_n^{(1)}=j_n$ and $z_n^{(3)}=h_n^{(1)}=j_n+i y_n$, where $i^2=-1$. The Riccati–Bessel factors are $\psi_n(u)=u j_n(u)$ and $\xi_n(u)=u h_n^{(1)}(u)$. For $s\in\{1,3\}$ write $Z=z_n^{(s)}(u)$ and $D=(u z_n^{(s)}(u))'$ with derivative in the argument. For $d\in\{e,o\}$ define

$$
\begin{aligned}
\mathbf M_{d1n}^{(s)}(u)&=(0,\pi_n f_d' Z,-\tau_n f_d Z),\\
\mathbf N_{d1n}^{(s)}(u)&=\frac1u(L_n p_n f_d Z,\tau_n f_d D,\pi_n f_d' D).
\end{aligned}
$$

Here $f_d'$ denotes differentiation in $\phi$ and the angles are suppressed. With time $t$, angular frequency $\omega>0$ and time factor $e^{-i\omega t}$, $s=1$ labels regular waves and $s=3$ outgoing waves.

## Depends on

- [Associated Legendre functions on the interval](../../../Analysis/operator-theory/compact-and-fredholm/spectrum-of-compact-operators/finite-energy-legendre-eigenproblems/associated-legendre-functions-on-the-interval.md): $p_n$ is the negative of the linked $P_n^1(\cos\theta)$.
- [An entire solution pair for the free radial equation](../../../Analysis/special-functions/bessel-functions/energy-normalized-free-radial-solutions/an-entire-solution-pair-for-the-free-radial-equation.md): the normalization of $j_n$ and $y_n$ at nonzero complex arguments.
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the real angular derivatives.
- [Complex derivative at a point](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md): the radial derivative in the complex argument.

## Proof depends on

None.

## Sources

- A. Lakhtakia and T. G. Mackay, [*Electromagnetic scattering by homogeneous, isotropic, dielectric-magnetic sphere with topologically insulating surface states*](https://arxiv.org/pdf/2003.12963v1), JOSA B 33 (2016), 603–609, arXiv:2003.12963v1, p. 2 for the time convention and Appendix, pp. 11–12, (53)–(57) at azimuthal order one. Equation (60) specifies the positive polar sign. The two functions in (57) are the derivatives of the Riccati–Bessel factors used here.
