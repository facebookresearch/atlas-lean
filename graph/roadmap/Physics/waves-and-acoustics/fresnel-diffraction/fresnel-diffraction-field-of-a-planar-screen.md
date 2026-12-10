# Fresnel diffraction field of a planar screen

The paraxial scalar field behind a planar screen with transmitting set $A$, lit by a coherent collimated beam of Gaussian profile, is defined by the Fresnel integral; the plane-wave field is defined as its limit as the beam becomes infinitely wide.

**Definition.** Fix a wavenumber $k>0$, write $\lambda=2\pi/k$, and use the time dependence $e^{-i\omega t}$. The screen lies in the plane $z=0$; a measurable set $A\subseteq\mathbb R^2$ is its transmitting part and $\mathbb R^2\setminus A$ is opaque. For a beam parameter $\varepsilon>0$ the incident field on the screen is $e^{-\varepsilon|\xi|^2}$, $\xi\in\mathbb R^2$: a monochromatic beam travelling along $+z$ with constant phase across the screen and Gaussian amplitude of width of order $\varepsilon^{-1/2}$. For $x\in\mathbb R^2$ and $z>0$ the *Fresnel field* of $A$ is

$$
U^{\varepsilon}_A(x,z)=\frac{k}{2\pi i z}\,e^{ikz}\int_A e^{-\varepsilon|\xi|^2}\exp\Big(\frac{ik|x-\xi|^2}{2z}\Big)\,d\xi ,
$$

which is absolutely convergent because the integrand is bounded by $e^{-\varepsilon|\xi|^2}$. The *plane-wave Fresnel field* is

$$
U_A(x,z)=\lim_{\varepsilon\to0^+}U^{\varepsilon}_A(x,z)
$$

at those $(x,z)$ where the limit exists. If $A$ is bounded the limit exists for all $(x,z)$ and equals the same integral without the Gaussian factor, by dominated convergence; for unbounded $A$, such as the region outside an opaque disk, the integrand without the Gaussian factor is not absolutely integrable and the limit serves as the definition.

The definition encodes three modeling assumptions: a scalar field in place of the electromagnetic field; Kirchhoff's boundary values, the incident field on $A$ and zero on the opaque part; and the paraxial (Fresnel) approximation $e^{ikr}/r\approx e^{ikz}e^{ik|x-\xi|^2/(2z)}/z$ of the Huygens–Fresnel kernel $e^{ikr}/(i\lambda r)$, $r$ the distance from $(\xi,0)$ to $(x,z)$. Results about $U^\varepsilon_A$ and $U_A$ are exact statements about this model; how well the model describes a physical screen is a separate question.

## Depends on

None.

## Proof depends on

None.

## Expansion

The factor $k/(2\pi iz)=1/(i\lambda z)$ normalizes the kernel so that the unobstructed screen $A=\mathbb R^2$ reproduces the incident plane wave in the limit $\varepsilon\to0^+$, which the page on [Babinet complementarity](babinet-complementarity-and-the-circular-aperture.md) states. For finite $\varepsilon$, $U^\varepsilon_{\mathbb R^2}$ is the paraxial field of a Gaussian beam with its waist on the screen, so the regularization has a physical reading: a coherent beam much wider than the obstacle.

## Sources

- M. Born and E. Wolf, *Principles of Optics*, 7th (expanded) edition, Cambridge University Press, 1999, ISBN 0-521-64222-1, Chapter 8 (the Huygens–Fresnel principle, Kirchhoff's theory and Fresnel diffraction).
- J. E. Harvey and J. L. Forgham, "The spot of Arago: New relevance for an old phenomenon", *American Journal of Physics* 52(3), pp. 243–247, 1984, doi:[10.1119/1.13681](https://doi.org/10.1119/1.13681).
