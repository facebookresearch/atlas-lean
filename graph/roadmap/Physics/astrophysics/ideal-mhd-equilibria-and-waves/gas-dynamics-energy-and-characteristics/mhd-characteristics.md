# Ideal MHD characteristics and the divergence constraint

Consider [ideal MHD](../ideal-mhd-dynamics.md) without gravity. Fix density $\rho>0$, gas pressure $p>0$, heat-capacity ratio $\gamma>1$, permeability $\mu_0>0$ and arbitrary velocity $u\in\mathbb R^3$ and magnetic field $B\in\mathbb R^3$. For any unit normal $n\in\mathbb R^3$ put

$$
U=u\cdot n,\qquad c_s^2=\frac{\gamma p}{\rho},\qquad
 a=\frac{B}{\sqrt{\mu_0\rho}},\qquad a_n=a\cdot n.
$$

Let $z=(r,q,v)$ collect the increments in $\rho,p,u$ as in the [gas characteristic problem](gas-characteristics.md), with gas operator $A_n$. Hold $B\cdot n$ fixed. Thus the magnetic increment $b$ lies in the plane $n^\perp=\{b\in\mathbb R^3:n\cdot b=0\}$. On this seven-dimensional state space use [magnetic pressure and tension](../magnetic-pressure-and-tension.md) and solenoidal induction. The normal coefficient $M_n$ is

$$
\begin{aligned}
(M_n(z,b))_{\mathrm{gas}}&= A_n z +
 \left(0,0,\frac{(B\cdot b)n-(B\cdot n)b}{\mu_0\rho}\right),\\
(M_n(z,b))_{\mathrm{magnetic}}&=U b+B(n\cdot v)-(B\cdot n)v.
\end{aligned}
$$

**Theorem.** For a speed parameter $\lambda$ write $x=\lambda-U$ and let $I$ be the identity on this space. Then

$$
\det(\lambda I-M_n)=
 x(x^2-a_n^2)\bigl[x^4-(c_s^2+|a|^2)x^2+c_s^2 a_n^2\bigr].
$$

The constrained system is hyperbolic: $M_n$ admits a real eigenbasis with these speeds **relative to the gas**, counted with multiplicity:

- entropy: $0$, with a density increment alone;
- Alfvén: $\pm a_n$;
- magnetosonic: $\pm\sqrt{w_+}$ (fast) and $\pm\sqrt{w_-}$ (slow). Here $w_+,w_-$ are the [squared frequencies for unit wavevector](../alfven-and-magnetosonic-dispersion.md) $k=n$, or equivalently the larger and smaller roots, allowing equality, of $w^2-(c_s^2+|a|^2)w+c_s^2a_n^2=0$.

The list allows coincidences, including propagation along or across the field and $B=0$.

## Depends on

- [Ideal MHD equations](../ideal-mhd-dynamics.md)
- [Magnetic pressure and tension](../magnetic-pressure-and-tension.md)
- [Gas characteristic operator and hyperbolicity convention](gas-characteristics.md)
- [Alfvén and magnetosonic dispersion relations](../alfven-and-magnetosonic-dispersion.md)
- [Characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)
- [Eigenvalues](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvectors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Eigenvalues as characteristic roots](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Eigenvector equation for a real symmetric operator](../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/apply-eigenvector-basis-real.md). For existence of a complete orthonormal eigenbasis, use the finite-dimensional real spectral theorem: `LinearMap.IsSymmetric.eigenvectorBasis` and `hasEigenvector_eigenvectorBasis`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`, lines 292–305.

## Sources

- [Finite-dimensional real spectral theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Spectrum.lean#L292-L305), `LinearMap.IsSymmetric.eigenvectorBasis` and its eigenvector property, for the symmetric operator after a change of variables.
- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, pp. 13–15, (3.14), (3.16)–(3.17), (3.30); §4.5, pp. 24–26, (4.31)–(4.43) and the discussion after (4.43); §5, pp. 30–31, (5.12)–(5.14), (5.19)–(5.22). We take the first axis along $n$ and use the signed projection $a_n$ rather than an angle in the polynomial.
- J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, [*Athena: A New Code for Astrophysical MHD*](https://iopscience.iop.org/article/10.1086/588755/pdf), Astrophys. J. Suppl. Ser. 178 (2008), 137–177, §4, p. 141, (29)–(30) and the discussion on either side; Appendix A3, p. 171, (A8)–(A12) and the degeneracy discussed after (A17). We use their seven-variable operator at fixed normal field. Their scaled magnetic field corresponds to $B/\sqrt{\mu_0}$ here. We use the signed normal component to label the Alfvén pair.
