# Fourier measure on the first Brillouin zone of the one-dimensional chain

**Fourier measure on the first Brillouin zone of the one-dimensional chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10).

For real lattice parameter $a$, `brillouinZoneMeasure` $a$ is Lebesgue measure on $\mathbb R$,
scaled by `ENNReal.ofReal` $(a/(2\pi))$ and restricted to $[-\pi/a, \pi/a]$. For $a > 0$ its density
on that interval is $a/(2\pi)$; for $a \le 0$ it is the zero measure.
