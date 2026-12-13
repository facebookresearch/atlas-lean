# Babinet complementarity and the on-axis field of a circular aperture

The Fresnel fields of complementary screens add up to the unobstructed beam; on the axis of a circular aperture of radius $a$ the plane-wave field is $e^{ikz}(1-e^{ika^2/(2z)})$, whose intensity $4\sin^2(\pi N/2)$ depends only on the Fresnel number $N=a^2/(\lambda z)$.

**Theorem.** Let $k>0$, $\lambda=2\pi/k$ and $U^\varepsilon_A$, $U_A$ be the [Fresnel diffraction fields](fresnel-diffraction-field-of-a-planar-screen.md).

1. *(Complementarity.)* For every measurable $A\subseteq\mathbb R^2$, $\varepsilon>0$, $x\in\mathbb R^2$ and $z>0$,

    $$
    U^\varepsilon_A(x,z)+U^\varepsilon_{\mathbb R^2\setminus A}(x,z)=U^\varepsilon_{\mathbb R^2}(x,z).
    $$

2. *(Unobstructed beam.)* For $\varepsilon>0$,

    $$
    U^\varepsilon_{\mathbb R^2}(x,z)=\frac{e^{ikz}}{1+2i\varepsilon z/k}\,\exp\Big(-\frac{\varepsilon|x|^2}{1+2i\varepsilon z/k}\Big),
    $$

    so $U_{\mathbb R^2}(x,z)=e^{ikz}$ for all $(x,z)$. Consequently, wherever one of $U_A(x,z)$ and $U_{\mathbb R^2\setminus A}(x,z)$ exists, so does the other, and $U_A+U_{\mathbb R^2\setminus A}=e^{ikz}$ there.

3. *(Circular aperture on the axis.)* Let $D_a=\{\xi:|\xi|<a\}$ with $a>0$. For $\varepsilon>0$ and $z>0$,

    $$
    U^\varepsilon_{D_a}(0,z)=\frac{e^{ikz}}{1+2i\varepsilon z/k}\Big(1-e^{-\varepsilon a^2}e^{ika^2/(2z)}\Big),
    $$

    hence $U_{D_a}(0,z)=e^{ikz}\big(1-e^{ika^2/(2z)}\big)$ and

    $$
    |U_{D_a}(0,z)|^2=4\sin^2\Big(\frac{ka^2}{4z}\Big)=4\sin^2\Big(\frac{\pi N}2\Big),\qquad N=\frac{a^2}{\lambda z}.
    $$

    So the on-axis intensity, in units of the incident intensity, vanishes exactly when $N$ is an even integer and equals $4$ exactly when $N$ is odd: the aperture uncovers an even or odd number of Fresnel half-period zones. Item 1 is Babinet's principle in this model. It relates amplitudes, not intensities: equal intensities for complementary screens follow where the unobstructed field vanishes, and in the plane-wave limit it vanishes nowhere.

## Depends on

- [Fresnel diffraction field of a planar screen](fresnel-diffraction-field-of-a-planar-screen.md)

## Proof depends on

- [Fresnel diffraction field of a planar screen](fresnel-diffraction-field-of-a-planar-screen.md)

## Expansion

Item 1 is linearity of the integral in the indicator of $A$. Item 2 uses [the Gaussian integral with a linear term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L315) (`GaussianFourier.integral_cexp_neg_mul_sq_norm_add`) on $\mathbb R^2$. Take the quadratic coefficient $\alpha=\varepsilon-ik/(2z)$, which has positive real part, and the linear term $(-ik/z)\langle x,\xi\rangle$; the dimension-two prefactor is $\pi/\alpha$. Item 3 uses polar coordinates on the axis: with $\alpha$ as before, $\int_{D_a}e^{-\alpha|\xi|^2}d\xi=\pi(1-e^{-\alpha a^2})/\alpha$, and $\frac{k}{2\pi iz}\cdot\frac{\pi}{\alpha}=\frac1{1+2i\varepsilon z/k}$. The intensity follows from $|1-e^{i\theta}|^2=4\sin^2(\theta/2)$ with $\theta=ka^2/(2z)=\pi N$.

## Sources

- M. Born and E. Wolf, *Principles of Optics*, 7th (expanded) edition, Cambridge University Press, 1999, ISBN 0-521-64222-1, Chapter 8 (Fresnel zones and Babinet's principle).
- J. E. Harvey and J. L. Forgham, "The spot of Arago: New relevance for an old phenomenon", *American Journal of Physics* 52(3), pp. 243–247, 1984, doi:[10.1119/1.13681](https://doi.org/10.1119/1.13681).
