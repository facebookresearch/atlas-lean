# Rolling without slipping down an inclined plane

In the scalar Newton–Euler model of a body of mass $m$, radius $R$ and axial moment of inertia $I$ rolling without slipping down a plane of inclination $\alpha$, the centre has constant acceleration $a = g\sin\alpha/(1+k)$ with $k = I/(mR^2)$, and after descending a height $h$ from rest its speed is $\sqrt{2gh/(1+k)}$.

Assume $m>0$, $R>0$, $I\ge0$, $g>0$ and $0<\alpha<\pi/2$, and, for $t\ge0$, the scalar model: the downslope centre coordinate $s$, velocity $v$, axial angular velocity $\omega$, acceleration $a$ and angular acceleration $\beta$ satisfy $s' = v$, $v' = a$ and $\omega' = \beta$; rolling without slipping is $v = R\omega$; and $ma = mg\sin\alpha - f$ and $I\beta = Rf$, where $f$ is the signed upslope friction force. Let $k = I/(mR^2)$. Then, for $t \ge 0$:

1. $a = g\sin\alpha/(1+k)$, which is positive.
2. $f = k\,mg\sin\alpha/(1+k)$, which is nonnegative. For a nonnegative static-friction coefficient $\mu_s$, the required force satisfies $|f| \le \mu_s mg\cos\alpha$ throughout the motion iff $\mu_s \ge k\tan\alpha/(1+k)$.
3. If $v(0) = 0$, then $v \ge 0$, and when $h = (s(t)-s(0))\sin\alpha$ is nonnegative, $v^2 = 2gh/(1+k)$ and $v = \sqrt{2gh/(1+k)}$.

If $I$ is $mR^2$, $mR^2/2$, or $2mR^2/5$, then $k$ is $1$, $1/2$, or $2/5$, respectively.

## Expansion

Proof prerequisites:

- [Work of a conservative force equals the potential decrease](../../particles-and-oscillations/work-of-a-conservative-force/conservative-force-work-eq-potential-dec.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 19-4 (rotational kinetic energy $\tfrac12I\omega^2$, used in item 3): [Chapter 19](https://www.feynmanlectures.caltech.edu/I_19.html).
- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016, Section 11.1 "Rolling Motion": Example 11.1 and Eq. (11.4) (acceleration and the static-friction condition for a cylinder rolling without slipping down an incline), and the subsection "Conservation of Mechanical Energy in Rolling Motion" ([section page](https://openstax.org/books/university-physics-volume-1/pages/11-1-rolling-motion)).
