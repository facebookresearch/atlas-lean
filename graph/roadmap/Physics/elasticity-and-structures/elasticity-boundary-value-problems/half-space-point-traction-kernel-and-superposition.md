# Half space point traction kernel and superposition

Let $X=(x,z)$ with $x\in\mathbb R^2$ and depth $z>0$ measured into a homogeneous isotropic elastic solid. Let $e_z$ point along increasing $z$. With shear modulus $\mu>0$, Poisson ratio $-1\lt\nu\lt1/2$ and $\lambda=2\mu\nu/(1-2\nu)$, use small strain and tension-positive stress:

$$
\varepsilon=\tfrac12\big(\nabla u+(\nabla u)^{\mathsf T}\big),\qquad
\sigma=2\mu\varepsilon+\lambda(\operatorname{div}u)I,\qquad
\operatorname{div}\sigma=0.
$$

The surface traction is $\sigma(-e_z)$, the opposite of the traction $\sigma e_z$ on an internal plane oriented toward increasing depth.

For a point force $F=(F_h,F_z)\in\mathbb R^2\times\mathbb R$ at the origin, put $r=|x|$, $\rho=|X|$, $d=\rho+z$, $w=F\cdot X$, $\gamma=1-2\nu$, $D=\operatorname{diag}(1,1,-1)$ and

$$
\psi=\frac{F_h\cdot x}{d}-F_z\log d,\qquad B=\nabla^2\psi.
$$

Here $B$ is the Hessian of $\psi$ in the three spatial coordinates and $I$ is the identity matrix. A displacement and its stress solving the problem are

$$
\begin{aligned}
4\pi\mu u_F(X)&=\frac{F}{\rho}+\frac{Xw}{\rho^3}+\gamma D\nabla\psi,\\
2\pi\sigma_F(X)&=-\frac{3wXX^{\mathsf T}}{\rho^5}
+\gamma\left(\frac{wI}{\rho^3}+\frac{DB+BD}{2}\right).
\end{aligned}
$$

Displacement decays as $O(\rho^{-1})$ and stress as $O(\rho^{-2})$ at infinity. The outward traction tends to zero at every surface point other than the origin. At the origin the load is a distribution, not a finite stress value: for every smooth compactly supported scalar test function $f$ on the surface,

$$
\lim_{z\downarrow0}\int_{\mathbb R^2}f(x)\,\sigma_F(x,z)(-e_z)\,d^2x=f(0)F.
$$

For a normal load $F=P e_z$, the radial and inward displacement components and the independent stress components in cylindrical coordinates are

$$
\begin{aligned}
4\pi\mu(u_r,u_z)&=P\left(\frac{rz}{\rho^3}-\frac{\gamma r}{\rho d},\ \frac{z^2}{\rho^3}+\frac{2(1-\nu)}{\rho}\right),\\
2\pi\sigma_{rr}&=P\left(\frac{\gamma}{\rho d}-\frac{3zr^2}{\rho^5}\right),\\
2\pi\sigma_{\theta\theta}&=P\gamma\left(\frac{z}{\rho^3}-\frac{1}{\rho d}\right),\\
2\pi(\sigma_{rz},\sigma_{zz})&=-\frac{3Pz^2}{\rho^5}(r,z).
\end{aligned}
$$

Here $\sigma_{zr}=\sigma_{rz}$, the circumferential displacement and other shears vanish, and axial values are limits from $r>0$.

For any integrable compactly supported vector traction $t$ on the surface, the fields

$$
(u,\sigma)(x,z)=\int_{\mathbb R^2}(u_{t(y)},\sigma_{t(y)})(x-y,z)\,d^2y
$$

satisfy the same equilibrium and decay conditions. Their outward traction has distributional trace $t$, zero off the loaded region. For bounded compactly supported pressure $p\ge0$ with $t=p e_z$, the inward displacement on the surface is the Boussinesq displacement with $E^*=2\mu/(1-\nu)$.

## Depends on

- [Cauchy traction vector](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Small strain tensor](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/small-strain.md)
- [Boussinesq normal surface displacement](../hertzian-contact/boussinesq-normal-surface-displacement.md)

## Proof depends on

- [Navier–Cauchy equation of linear isotropic elastodynamics](../linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md): the static case with no body force.
- [Traction on the opposite face](../linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction-neg.md)
- [Nonnegative polar integration on the complex plane](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- Check the vector equilibrium equation and the distributional boundary limit separately, including the horizontal components.
- Pass from point forces to surface tractions at positive depth and then take the surface trace.

## Related topics

- [Boussinesq vertical stress under a point load](../boussinesq-point-load-on-an-elastic-half-space/boussinesq-vertical-stress.md): the compression-positive check on $-\sigma_{zz}$ for $z>0$.
- [The Boussinesq radial resultant equals the load at positive depth](../boussinesq-point-load-on-an-elastic-half-space/integral-boussinesq-resultant.md): a check on the vertical resultant only.

## Sources

- S. P. Timoshenko and J. N. Goodier, *Theory of Elasticity*, 3rd edition, McGraw-Hill, 1970, Section 138 (not read; unverified), for context.
- The vector kernel, its boundary trace and superposition in this formulation are derived here.
