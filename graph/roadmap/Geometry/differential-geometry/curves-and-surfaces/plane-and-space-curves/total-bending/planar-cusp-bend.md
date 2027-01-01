# Total bend of a planar cusp example

**Lemma (Petrunin and Zamora Barrera, semisolution to Exercise 6.4, p. 191, case $a=1$).** Let $\gamma:[0,2\pi]\to\mathbb R^2$ be the smooth map $\gamma(t)=(t+\sin t,\cos t)$, with velocity $\gamma'(t)=(1+\cos t,-\sin t)$ for $t\in[0,2\pi]$. Its only zero velocity is at $t=\pi$. Write $\|\cdot\|$ for the Euclidean norm on $\mathbb R^2$. For $t\ne\pi$ let $T(t)=\gamma'(t)/\|\gamma'(t)\|$ be the forward unit tangent. Its limits from the left and right are $T(\pi^-)=(0,-1)$ and $T(\pi^+)=(0,1)$, respectively. Thus the unsigned corner angle at the cusp is $\arccos\langle T(\pi^-),T(\pi^+)\rangle=\pi$, with the Euclidean inner product.

On $[0,\pi)$ and $(\pi,2\pi]$, define the unsigned curvature by $\kappa(t)=\|T'(t)\|/\|\gamma'(t)\|$. Factoring $2\cos(t/2)$ out of $\gamma'(t)$ gives $T(t)=(\cos(t/2),-\sin(t/2))$ on the first arc and its negative on the second. Hence $\kappa(t)\|\gamma'(t)\|=\|T'(t)\|=1/2$ on both arcs. The two improper arclength integrals are

$$
\lim_{r\uparrow\pi}\int_0^r\kappa(t)\|\gamma'(t)\|\,dt=\frac{\pi}{2},
\qquad
\lim_{r\downarrow\pi}\int_r^{2\pi}\kappa(t)\|\gamma'(t)\|\,dt=\frac{\pi}{2},
$$

where $r$ is the cutoff approaching the cusp from the indicated side. The total unsigned bend, or total curvature, of the interval traversal is the sum of these two integrals and the interior corner angle:

$$
\frac{\pi}{2}+\pi+\frac{\pi}{2}=2\pi.
$$

No curvature value at the singular parameter is used.

## Depends on

- [Unsigned corner angle at a joint](unsigned-corner-angle.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, arXiv:2012.11814v7](https://arxiv.org/pdf/2012.11814v7), §3C, p. 29, formula ➋ (curvature in a general parameter); §3E, p. 31, formula ➌ and Observation 3.10 (the curvature integral and its interpretation as the length traced by the unit tangent); semisolution to Exercise 6.4, p. 191, case $a=1$ (the velocity, the two regular-arc contributions, and the reversal).
