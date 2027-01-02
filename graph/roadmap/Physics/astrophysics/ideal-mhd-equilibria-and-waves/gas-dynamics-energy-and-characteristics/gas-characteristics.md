# Gas dynamics: entropy, vorticity and sound characteristics

Use the [adiabatic perfect-gas equations](euler-poisson-gas.md) without gravity. Fix a state with mass density $\rho>0$, pressure $p>0$, velocity $u\in\mathbb R^3$ and heat-capacity ratio $\gamma>1$. Choose any unit normal $n\in\mathbb R^3$ and put

$$
U=u\cdot n,\qquad c_s=\sqrt{\gamma p/\rho}.
$$

Let $z=(r,q,v)\in\mathbb R\times\mathbb R\times\mathbb R^3$ denote increments in $\rho,p,u$, respectively. The coefficient of differentiation in direction $n$ in the first-order system is the linear map

$$
A_n z=U z+\left(\rho\, n\cdot v,\ \gamma p\,n\cdot v,\ \frac{q}{\rho}n\right).
$$

Characteristic speeds are the eigenvalues of $A_n$. We call the system hyperbolic when every such map admits a basis of real eigenvectors with real speeds.

**Theorem.** Gas dynamics is hyperbolic in this sense. For any orthonormal basis $t_1,t_2$ of the plane normal to $n$, the following list gives an eigenbasis with the indicated speeds:

- Entropy: $(1,0,0)$ at $U$.
- Vorticity: $(0,0,t_1)$ and $(0,0,t_2)$ at $U$.
- Sound: $(\rho,\gamma p,\pm c_s n)$ at $U\pm c_s$, with matching signs.

Thus in the fluid frame the first three modes have zero speed and the acoustic pair have speeds $\pm c_s$.

## Depends on

- [Adiabatic pressure and gas motion](euler-poisson-gas.md)
- [Eigenvalues](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenvectors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §4.5, pp. 24–25, (4.31)–(4.38) and the mode descriptions after (4.38). We write the normal and two transverse directions in place of the coordinate axes.
- J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, [*Athena: A New Code for Astrophysical MHD*](https://iopscience.iop.org/article/10.1086/588755/pdf), Astrophys. J. Suppl. Ser. 178 (2008), 137–177, Appendix A1, p. 170, (A1)–(A4). We move pressure from last to second and multiply their two acoustic columns by $\rho$.
