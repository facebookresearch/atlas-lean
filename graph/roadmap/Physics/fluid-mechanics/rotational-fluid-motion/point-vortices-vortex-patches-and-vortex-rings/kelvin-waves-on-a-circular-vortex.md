# Kelvin waves on a circular vortex

Take a Rankine vortex of radius $a>0$ and core vorticity $\omega\ne0$ in an ideal incompressible liquid of uniform density under conservative body forces. In polar coordinates $(r,\theta)$ consider a small planar disturbance of the material boundary,

$$
r=a+\alpha\cos(s\theta-\sigma t),
$$

with integer $s\ge1$, nonzero amplitude $|\alpha|\ll a$, time $t$ and frequency $\sigma$. Prescribe a perturbation that is irrotational separately inside and outside the patch, regular at the centre and with velocity decaying at infinity. In the convention $(u,v)=(-\psi_y,\psi_x)$, the interior and exterior expressions for the perturbation stream function about the reference circle $r=a$ have a common first-order amplitude $A$:

$$
\psi_1(r,\theta,t)=A\cos(s\theta-\sigma t)
\begin{cases}
(r/a)^s,&0<r<a,\\
(a/r)^s,&r>a.
\end{cases}
$$

At the moving interface, match the total velocities using their one-sided expansions about $r=a$ to first order in $\alpha$ and $A$. Equate the fluid and interface normal velocities there to the same order. The frequency and the wave's angular velocities in space and relative to the rotating core are respectively

$$
\sigma=\frac{s-1}{2}\omega,\qquad
\frac{\sigma}{s}=\frac{s-1}{2s}\omega,\qquad
\frac{\sigma}{s}-\frac{\omega}{2}=-\frac{\omega}{2s}.
$$

## Depends on

- [Rankine vortex with a circular core](rankine-vortex.md)

## Proof depends on

None.

## Informally uses

- [Material transport of vortex lines](../helmholtz-material-vorticity-conservation.md) motivates the material boundary condition.

## Remarks

The source's claims beyond the statement above. For $s=2$ the first-order shape is elliptic and turns at $\omega/4$ (Art. 158, p. 231, following (9)).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. VII, Art. 146, pp. 203–204 (opening and (1)); Art. 158, opening on p. 230 and (1)–(9), p. 231.
