# Andréasson's sharp 2M/R ≤ 8/9 compactness bound for Einstein–Vlasov systems

Every static, spherically symmetric solution of the Einstein equations whose matter has nonnegative energy density and radial pressure and satisfies the trace-type inequality $p+2p_T\le\Omega\rho$ obeys a sharp Buchdahl-type bound on its compactness. Vlasov matter, a collisionless gas of particles of equal positive rest mass, satisfies this inequality with $\Omega=1$, so every static spherically symmetric Einstein–Vlasov configuration satisfies $2M/R\le8/9$ without the monotone-density and isotropic-pressure hypotheses of Buchdahl's inequality.

Setting: Use geometrized units $G=c=1$ and the metric

$$
ds^2=-e^{2\mu(r)}dt^2+e^{2\lambda(r)}dr^2+r^2\left(d\theta^2+\sin^2\theta\,d\varphi^2\right),
$$

with a regular center $\lambda(0)=0$ and asymptotic flatness $\mu,\lambda\to0$ as $r\to\infty$. The matter has energy density $\rho(r)$, radial pressure $p(r)$ and tangential pressure $p_T(r)$, and the static Einstein equations are

$$
e^{-2\lambda}\left(2r\lambda'-1\right)+1=8\pi r^2\rho,\qquad e^{-2\lambda}\left(2r\mu'+1\right)-1=8\pi r^2p,
$$

together with the angular equation, which contains $p_T$. Conservation of the stress–energy tensor, which follows from the Einstein equations, gives the Tolman–Oppenheimer–Volkoff equation $p'=-\mu'(\rho+p)-\frac{2}{r}(p-p_T)$; the two displayed equations alone do not involve $p_T$. The quasi-local mass is $m(r)=4\pi\int_0^r s^2\rho(s)\,ds$, so that $e^{-2\lambda}=1-2m(r)/r$. If the matter is supported in $r\le R$, then $M=m(R)$ is the ADM mass and $R$ is the area radius of the boundary. For Vlasov matter with phase-space density $f\ge0$ of particles of unit rest mass, $\rho=\int\sqrt{1+|v|^2}\,f\,dv$ and the pressures are the corresponding second momentum moments weighted by $1/\sqrt{1+|v|^2}$.

**Theorem (Andréasson 2008).** Let $(\mu,\lambda,\rho,p,p_T)$ be a regular static spherically symmetric solution of the Einstein equations with $2m(r)/r<1$ for all $r>0$, and assume $\rho\ge0$, $p\ge0$ and $p+2p_T\le\Omega\rho$ for a constant $\Omega>0$. Then

$$
\sup_{r>0}\frac{2m(r)}{r}\le\frac{(1+2\Omega)^2-1}{(1+2\Omega)^2},
$$

and this bound is sharp within the stated class of matter models. Vlasov matter satisfies $p+2p_T\le\rho$, so every static spherically symmetric solution of the Einstein–Vlasov system satisfies $2M/R\le\sup_{r>0}2m(r)/r\le8/9$.

## Depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Proof depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Expansion

1. Define static spherically symmetric metrics in Schwarzschild coordinates, the regular-center condition and asymptotic flatness.
2. Derive the two radial equations above from the Einstein equations, and the TOV equation from conservation (the contracted Bianchi identity), for the anisotropic stress-energy tensor $\mathrm{diag}(\rho,p,p_T,p_T)$ in an orthonormal frame.
3. Define $m(r)$, prove $e^{-2\lambda}=1-2m/r$, and identify $m(R)$ with the ADM mass for compactly supported matter.
4. Define the moments of a Vlasov distribution and prove the pointwise inequality $p+2p_T\le\rho$ for particles of positive rest mass.
5. Combine the Einstein equations and the TOV equation into an integral inequality for $2m(r)/r$ in terms of $\int_0^r s^2(\rho+p+2p_T)\,ds$, and close it with $p+2p_T\le\Omega\rho$.
6. Optimize the resulting one-variable inequality to obtain $1-(1+2\Omega)^{-2}$, and specialize to $\Omega=1$ to obtain $8/9$.
7. Prove sharpness by a sequence of admissible configurations with matter concentrating in thin shells along which $\sup_r2m(r)/r$ tends to the bound.

## Sources

- H. Andréasson, "Sharp bounds on $2m/r$ of general spherically symmetric static objects," Journal of Differential Equations 245 (2008), 2243–2266. DOI: 10.1016/j.jde.2008.05.010. Main theorem as stated in the abstract and introduction: the bound $\left((1+2\Omega)^2-1\right)/(1+2\Omega)^2$, its sharpness, and recovery of $8/9$ for $\Omega=1$. Preprint arXiv:gr-qc/0702137.
