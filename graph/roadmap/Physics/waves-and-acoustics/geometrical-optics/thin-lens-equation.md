# Thin-lens equation and lensmaker's formula

A thin lens of index $n$ in air with surface radii $R_1$ and $R_2$ has power $1/f = (n-1)(1/R_1-1/R_2)$; it images paraxially by $1/s + 1/s' = 1/f$ with transverse magnification $-s'/s$, and thin lenses in contact add their powers.

Apply [paraxial refraction at a spherical surface](paraxial-refraction-at-a-spherical-surface.md) twice, at surfaces with radii $R_1$ then $R_2$ (curvature $1/R_i = 0$ for a flat face), separated by negligible thickness, with indices $1$, $n$, $1$, $n>0$, $n\ne1$. Define the power $\Pi = (n-1)(1/R_1-1/R_2)$. For an axial object at $s>0$ the final image distance satisfies

$$\frac1s + \frac1{s'} = \Pi,$$

with $s'$ infinite when $1/s = \Pi$; if $\Pi\ne0$ the focal length is $f = 1/\Pi$. For $1/s\ne\Pi$ the transverse magnification is $-s'/s$. Two thin lenses of powers $\Pi_1,\Pi_2$ separated by distance $d\ge0$ along the axis form a system of effective power $\Pi_{\mathrm{eff}} = \Pi_1+\Pi_2-d\,\Pi_1\Pi_2$; if $\Pi_{\mathrm{eff}}\ne0$, its inverse is the effective focal length, measured from the second principal plane; in contact ($d=0$) the powers add.

## Depends on

- [Paraxial refraction at a spherical surface](paraxial-refraction-at-a-spherical-surface.md)

## Proof depends on

- [Paraxial refraction at a spherical surface](paraxial-refraction-at-a-spherical-surface.md)

## Expansion

The first surface gives an intermediate image at $s_1'$ with $1/s + n/s_1' = (n-1)/R_1$; for zero thickness it is an object at $-s_1'$ for the second surface, giving $-n/s_1' + 1/s' = (1-n)/R_2$. Adding eliminates $s_1'$. The magnifications of the two surfaces multiply to $-s'/s$ since the indices cancel. The two-lens power is the composition of the paraxial ray-transfer maps.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 27-3 to 27-5: [Chapter 27](https://www.feynmanlectures.caltech.edu/I_27.html).
- L. Lundström, P. Jansson and J. Larsson, *Formulas and theory for SK2300 Optical Physics*, course summary, KTH Royal Institute of Technology (2 September 2014), Session 3, "Thin lenses" (lensmaker's formula and $M_T = -s_i/s_o$), and Session 4, "System of thin lenses" ($1/f_{\mathrm{eff}} = 1/f_1+1/f_2-d/(f_1f_2)$, with principal planes): [summary (PDF)](https://www.kth.se/social/upload/54060bdbf276547e2ec292ba/SK2300%20Summary.pdf).
