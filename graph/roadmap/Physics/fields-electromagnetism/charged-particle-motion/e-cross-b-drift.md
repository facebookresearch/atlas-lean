# Drift of a charge in crossed uniform electric and magnetic fields

In perpendicular uniform fields $E$ and $B$, a nonrelativistic charge moves as a uniform drift at velocity $E\times B/|B|^2$, of speed $|E|/|B|$, plus the circular or helical motion it would have in $B$ alone.

Let $q \ne 0$, $m > 0$, and let $E, B \in \mathbb R^3$ be constant with $B \ne 0$ and $E\cdot B = 0$. Put

$$v_d = \frac{E\times B}{|B|^2}, \qquad |v_d| = \frac{|E|}{|B|} .$$

Then $E + v_d\times B = 0$, and $x \in C^2(\mathbb R; \mathbb R^3)$ solves the nonrelativistic Lorentz equation $m\ddot x = q(E + \dot x\times B)$ if and only if $w = \dot x - v_d$ solves $m\dot w = q\, w\times B$. Hence every solution is

$$x(t) = x(0) + v_d\, t + y(t),$$

where $y$ is a motion in the field $B$ alone: uniform circular motion with angular velocity $-qB/m$ in the plane perpendicular to $B$ plus a uniform motion along $B$. The drift is independent of $q$ and $m$. A particle starting at rest in the plane perpendicular to $B$ traces a cycloid.

The nonrelativistic law is accurate when $|v_d|$ and the circling speed are small compared with $c$; in the relativistic setting the decomposition holds in the frame moving with $v_d$ when $|E| < c|B|$.

## Depends on

None.

## Proof depends on

- [Helical motion of a charge in a uniform magnetic field](helical-motion-in-a-uniform-magnetic-field.md)

## Expansion

Compute $v_d\times B = ((E\cdot B)B - |B|^2 E)/|B|^2 = -E$. Substituting $\dot x = v_d + w$ cancels $E$ exactly, leaving the pure magnetic equation, whose solutions are those of the uniform-field helix at $\gamma = 1$. For the cycloid, $w(0) = -v_d$ is perpendicular to $B$ and the circle has radius $m|v_d|/(|q|\,|B|)$, so the guiding centre moves at $v_d$ and the particle comes to rest once per period. The source argues by transforming to the frame moving with the drift.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 29-8; free online edition, California Institute of Technology, [Chapter 29](https://www.feynmanlectures.caltech.edu/II_29.html).
