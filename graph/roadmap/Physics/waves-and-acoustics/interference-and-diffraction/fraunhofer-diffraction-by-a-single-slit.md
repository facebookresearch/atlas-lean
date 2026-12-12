# Fraunhofer diffraction by a single slit

A slit of width $a$, uniformly illuminated at normal incidence by monochromatic light of wavelength $\lambda$, has scalar Fraunhofer intensity proportional to $\sin^2\beta/\beta^2$ with $\beta = \pi a\sin\theta/\lambda$; this is the limit of $N$ coherent sources filling the slit, and, when $a\ge\lambda$, its first zeros are at $\sin\theta=\pm\lambda/a$ (for $a<\lambda$ the intensity has no zero).

Let $a,\lambda>0$ and $\beta = \pi a\sin\theta/\lambda$. The normalised continuum amplitude is

$$\frac1a\int_{-a/2}^{a/2}e^{2\pi iy\sin\theta/\lambda}\,dy = \frac{\sin\beta}{\beta}\quad(\beta\ne0),$$

and $1$ at $\beta = 0$. With $N$ coherent unit sources spaced $a/N$ across the slit, the phase step is $\varphi_N = 2\beta/N$ and the [$N$-source intensity](intensity-of-n-equally-spaced-coherent-sources.md) satisfies $I_N(\varphi_N)/N^2 = \sin^2\beta/(N^2\sin^2(\beta/N))$ whenever $\sin(\beta/N)\ne0$. For every real $\beta\ne0$ this holds for all large $N$, and the ratio tends to $\sin^2\beta/\beta^2$ as $N\to\infty$; at $\beta = 0$ both sides equal $1$. The intensity vanishes exactly at the angles with $\beta\in\pi\mathbb Z\setminus\{0\}$ (there are none when $a<\lambda$, since $|\beta|\le\pi a/\lambda$ for real $\theta$), so for $a\ge\lambda$ the central maximum has angular half-width given by $\sin\theta=\lambda/a$; this sets the diffraction limit of resolution for an aperture of width $a$.

## Depends on

- [Intensity of N equally spaced coherent sources](intensity-of-n-equally-spaced-coherent-sources.md)

## Proof depends on

- [Intensity of N equally spaced coherent sources](intensity-of-n-equally-spaced-coherent-sources.md)

## Expansion

The integral is elementary. The limit uses $N\sin(\beta/N)\to\beta$. The zeros of $\sin\beta/\beta$ are the nonzero multiples of $\pi$; a real angle reaches $\beta = \pm\pi$ only if $\pi a/\lambda\ge\pi$. For $a = \lambda/2$, for example, the intensity at $\theta = 90^\circ$ is $4/\pi^2$ of the central value. Half-width is measured from the centre to the first zero, as in the Rayleigh criterion.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 30-1 and 30-6: [Chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 27-7: [Chapter 27](https://www.feynmanlectures.caltech.edu/I_27.html).
- MIT OpenCourseWare, *Physics II: Electricity and Magnetism* (8.02, Spring 2007), [Chapter 14, Interference and Diffraction](https://ocw.mit.edu/courses/8-02-physics-ii-electricity-and-magnetism-spring-2007/c1ef2e99446d7c4255e32752af8f6d26_ch14_inter_diffr.pdf), Eqs. (14.5.2)–(14.5.4) for the dark fringes and (14.6.14)–(14.6.17) for the finite sum and its continuum limit. The chapter’s total phase difference is twice $\beta$ as defined here.
