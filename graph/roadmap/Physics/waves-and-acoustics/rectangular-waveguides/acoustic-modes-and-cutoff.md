# Acoustic modes and cut-off frequencies in a rigid rectangular duct

Let $a,b,c>0$. Model linear acoustics in the duct $x>0$, $0<y<a$, $0<z<b$. The fluid is inviscid, homogeneous and at rest; sound travels at speed $c$. At angular frequency $\omega>0$ write the pressure perturbation as $\operatorname{Re}(P(x,y,z)e^{-i\omega t})$, with $t$ denoting time and $i^2=-1$. The source-free problem for the complex amplitude is

$$
\Delta P+(\omega/c)^2P=0,\qquad
P_y=0\ \text{at }y=0,a,\qquad P_z=0\ \text{at }z=0,b,
$$

with the derivatives taken classically. The zero normal derivatives model rigid walls. No end condition is imposed at $x=0$.

For each pair of integers $m,n\geq 0$, put

$$
\omega_{mn}=c\sqrt{(m\pi/a)^2+(n\pi/b)^2}.
$$

The problem admits the following mode of cut-off angular frequency $\omega_{mn}$, for any nonzero complex amplitude $A$:

$$
P(x,y,z)=A\cos(m\pi y/a)\cos(n\pi z/b)e^{ikx},\qquad
\omega^2=c^2\big(k^2+(m\pi/a)^2+(n\pi/b)^2\big).
$$

Choose the axial wavenumber $k$ with $\operatorname{Re}k\geq 0$ and $\operatorname{Im}k\geq 0$. For $\omega>\omega_{mn}$ the mode propagates towards increasing $x$ with $k$ real and positive. For $0<\omega<\omega_{mn}$ it is evanescent: the axial factor is $e^{-\kappa x}$ with $\kappa=\sqrt{\omega_{mn}^2-\omega^2}/c$. At equality $k=0$ for this mode. The plane mode $m=n=0$ propagates at every positive frequency.

## Depends on

- [The acoustic Helmholtz equation](../acoustic-helmholtz-and-radiation/linearized-acoustic-helmholtz-equation.md)

## Proof depends on

None.

## Related topics

- [Cut-off for the electromagnetic TE10 mode](te10-mode-of-a-rectangular-waveguide-in-a-homogeneous-medium.md)

## Sources

- Lord Rayleigh, [*The Theory of Sound*, vol. II](https://archive.org/details/theoryofsound02raylrich/page/72/mode/2up), 2nd ed., Macmillan, 1896, §268, (1)–(7), pp. 72–74, including the discussion after (7). Rayleigh uses velocity potential, takes $z$ along the duct and retains the outgoing or decaying wave beyond a driver at $z=0$. Here the axis is $x$ and only the individual modes are specified, not the driving data.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://web.archive.org/web/20260919233706/https://sjoerdr.win.tue.nl/papers/boek.pdf#page=192), Eindhoven University of Technology, 6 September 2026, §7.1, (7.1)–(7.8), pp. 177–178, and §7.3, separated factors and (7.22), pp. 183–184. These give the pressure modes and square root used here, with dimensions restored, $m,n$ interchanged and the complex time convention conjugated.
