# Larmor's theorem

Viewed from a frame rotating about the field direction with the Larmor angular velocity $-qB/(2m)$, a charge in an axially symmetric force field plus a uniform magnetic field moves as if the magnetic field were absent, apart from a force toward the axis of second order in $B$.

Let $q\ne0$, $m>0$, and let $B\in\mathbb R^3$ be constant. Write $[b]_\times x=b\times x$ and $\omega_L=-qB/(2m)$. Let $U$ be open and invariant under $S_\theta=\exp(\theta[B]_\times)$ for every real $\theta$, and let $F:U\to\mathbb R^3$ be continuous with $F(S_\theta x)=S_\theta F(x)$. On an open time set $I$, let $s:I\to U$ be twice differentiable and put $r(t)=\exp(t[\omega_L]_\times)s(t)$. Then $r$ is also twice differentiable with values in $U$. Writing $r'=s$ for the rotating trajectory, $r$ solves the nonrelativistic equation

$$m\ddot r = F(r) + q\,\dot r\times B$$

if and only if $r'$ solves

$$m\ddot r' = F(r') + m\,\omega_L\times(\omega_L\times r') .$$

The extra term equals $-m|\omega_L|^2 r'_\perp$, where $r'_\perp$ is the component perpendicular to $B$: it points toward the axis, with magnitude $q^2 |B|^2 |r'_\perp|/(4m)$, and is the sum of the outward centrifugal force of the rotating frame and the inward magnetic force on the frame's velocity. At each fixed position, scaling $B$ by $\varepsilon$ multiplies the correction by $\varepsilon^2$, so its derivative at $\varepsilon=0$ vanishes. Dropping the quadratic term gives the field-free equation to first order; the angular speed of the frame is $|q|\,\lVert B\rVert/(2m)$. For an electron, $q = -q_e$ and $\omega_L = q_e B/(2m)$.

## Remarks

The source's claims beyond the statement above. Feynman, Leighton and Sands, vol. II, §34-5: “the motion with a weak magnetic field is always one of the no-field solutions with an added rotation”.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 34-5, Eqs. (34.18)–(34.22); free online edition, California Institute of Technology, [Chapter 34](https://www.feynmanlectures.caltech.edu/II_34.html). This section gives the weak-field cancellation for a central force; it does not derive the exact quadratic remainder or state the extension to an arbitrary axially equivariant force on an open domain.
