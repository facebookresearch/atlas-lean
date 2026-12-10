# Fraunhofer pattern of two finite-width slits

In the scalar Fraunhofer approximation, two coherently and normally illuminated slits of width $a$ with centres $d\ge a$ apart give the normalised far-field intensity $F(\theta) = (\sin\beta/\beta)^2\cos^2(\delta/2)$ with $\beta = \pi a\sin\theta/\lambda$ and $\delta = 2\pi d\sin\theta/\lambda$: a single-slit envelope times a two-source fringe factor, with $F(0) = 1$.

**Model.** A monochromatic scalar wave of wavelength $\lambda>0$ (wavenumber $k = 2\pi/\lambda$, as on [the wavenumber page](../frequency-wavenumber-and-wavelength/wavenumber.md)) falls normally and uniformly on a thin opaque screen with two long parallel slits of width $a>0$ centred at $y = \pm d/2$, $d\ge a$. The far-field amplitude in the direction at angle $\theta$ to the normal, in the plane perpendicular to the slits, is taken to be proportional to $\int_{\text{apertures}}e^{-iky\sin\theta}\,dy$. Then:

$$\int_{\text{apertures}}e^{-iky\sin\theta}\,dy = 2a\,\frac{\sin\beta}{\beta}\cos\frac{\delta}{2},\qquad F(\theta) = \left(\frac{\sin\beta}{\beta}\right)^2\cos^2\frac{\delta}{2},$$

with $\sin\beta/\beta := 1$ at $\beta = 0$, so $F(0) = 1$. Consequently:

1. **Zeros.** $F(\theta) = 0$ exactly when $a\sin\theta = n\lambda$ for an integer $n\ne0$ (envelope zeros) or $d\sin\theta = (m+\tfrac12)\lambda$ for an integer $m$ (fringe zeros).
2. **Fringe maxima.** The fringe factor equals $1$ exactly at $d\sin\theta = m\lambda$, where $F = (\sin\beta_m/\beta_m)^2$ with $\beta_m = \pi ma/d$; an order exists only if $|m|\lambda\le d$, so that $|\sin\theta|\le1$. The order $m\ne0$ is missing exactly when $ma/d$ is a nonzero integer. The orders inside the central envelope lobe $|a\sin\theta|<\lambda$ are the integers with $|m|<d/a$ and $|m|\lambda\le d$; when $a\ge\lambda$ the second condition follows from the first, and there are $2\lceil d/a\rceil-1$ of them.
3. **Maxima of $F$.** For $-\pi/2<\theta<\pi/2$, inside the central envelope lobe, only the central maximum of $F$ lies exactly at a fringe maximum: at $d\sin\theta = m\lambda$ with $m\ne0$ in that lobe, the derivative of $F$ has the sign of the envelope's derivative, which is nonzero there, so the true maximum is displaced toward $\theta = 0$. Outside the central lobe a fringe maximum can coincide with an extremum of the envelope, and then it is also a critical point of $F$.
4. **Screen coordinates.** On a screen at distance $L$ with $|y|\ll L$, $\sin\theta\approx y/L$ and the fringe spacing is $\lambda L/d$.

**Limitations.** The formula is a scalar diffraction approximation, not a consequence of Maxwell's equations without further assumptions: it ignores polarization and the field's behaviour at the slit edges (good for $a\gg\lambda$), omits the obliquity factor (good at small angles), and needs the far-field condition $L\gg(d+a)^2/\lambda$. An ideal coherent point source gives full contrast; a source of finite extent radiating incoherently, or limited temporal coherence, can reduce it (see [fringe visibility](fringe-visibility-of-two-partially-coherent-beams.md)).

## Expansion

Each slit contributes $\int_{c-a/2}^{c+a/2}e^{-iky\sin\theta}dy = a\,e^{-ikc\sin\theta}\sin\beta/\beta$ with $c = \pm d/2$, and $e^{i\delta/2}+e^{-i\delta/2} = 2\cos(\delta/2)$. Items 1 to 3 read off the factors; at a fringe maximum the fringe factor has zero derivative and value $1$, so $F'$ equals the envelope's derivative. The fringe factor is the $N = 2$ case of the intensity of $N$ equally phased coherent sources, and the envelope is the single-slit Fraunhofer pattern.

Statement prerequisites:

- [Wavenumber k = 2π/λ](../frequency-wavenumber-and-wavelength/wavenumber.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. I, Secs. 30-1 and 30-6: [chapter page](https://www.feynmanlectures.caltech.edu/I_30.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. I, Sec. 29-5: [chapter page](https://www.feynmanlectures.caltech.edu/I_29.html).
- T. Young, The Bakerian Lecture: Experiments and calculations relative to physical optics, *Philosophical Transactions of the Royal Society of London* 94 (1804) 1–16, [doi:10.1098/rstl.1804.0001](https://doi.org/10.1098/rstl.1804.0001).
