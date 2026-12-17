# Schwarzschild metric

The positive-mass Schwarzschild exterior is a static, spherically symmetric vacuum solution of Einstein's equations. In geometric units it is $-(1 - 2M/r)\,dt^2 + (1 - 2M/r)^{-1} dr^2 + r^2 d\Omega^2$, with horizon radius $r_s = 2GM/c^2$.

Work in geometric units $G = c = 1$ and fix $M > 0$. The *Schwarzschild exterior* is the manifold $\mathbb{R}_t \times (2M, \infty)_r \times S^2$ with the Lorentzian metric

$$
g = -\Big(1 - \frac{2M}{r}\Big) dt^2 + \Big(1 - \frac{2M}{r}\Big)^{-1} dr^2 + r^2 \big(d\theta^2 + \sin^2\theta\, d\varphi^2\big) .
$$

The same formula on $\mathbb{R}_t \times (0, 2M)_r \times S^2$ defines the interior region, where $r$ is a time coordinate.

1. $g$ is Ricci-flat on both regions: $\mathrm{Ric}(g) = 0$.
2. The Kretschmann scalar is $R_{abcd} R^{abcd} = 48 M^2 / r^6$; it stays bounded as $r \to 2M$ and is unbounded as $r \to 0$.
3. $\partial_t$ is a Killing field, timelike for $r > 2M$, and the rotations of $S^2$ act by isometries.
4. The area of the sphere $\{t = t_0, r = r_0\}$ is $4\pi r_0^2$, and as $r_0 \downarrow 2M$ it tends to the *horizon area* $A = 16\pi M^2$.
5. $g_{tt} = -(1 + 2\Phi)$ with $\Phi = -M/r$, the Newtonian potential of a point mass $M$.

In SI units $2M$ stands for $r_s = 2GM/c^2$ and $A = 16\pi G^2 M^2 / c^4$. The coordinate singularity at $r = 2M$ is removed by [Kruskal–Szekeres coordinates](kruskal-szekeres-coordinates.md); the curvature singularity at $r = 0$ is not.

## Depends on

- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md): the curvature convention and the Ricci tensor of a Lorentzian metric used in parts 1 and 2; $\mathrm{Ric}(g) = 0$ is its vacuum case with $\Lambda = 0$

## Proof depends on

- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md): the Riemann and Ricci tensors whose components the proof computes

## Expansion

For parts 1 and 2, compute the curvature from $g_{tt}=-f$, $g_{rr}=1/f$ and the round angular metric, where $f(r)=1-2M/r$. These components work on both $0<r<2M$ and $r>2M$; the Schwarzschild chart excludes $r=2M$. Writing $f=e^{2a}=e^{-2b}$ with real $a,b$ would restrict the computation to the exterior. A useful precursor is the Ricci tensor of this metric for a general smooth, nonvanishing $f$. Parts 3 to 5 are immediate. This page assumes $M>0$; spherical symmetry and the vacuum equations alone do not imply that sign. For example, setting $M=0$ in the metric gives flat Minkowski spacetime. The classification by Birkhoff's theorem is a separate result. The pages of this folder use this metric as their common model.

## Sources

- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), ch. 7, Eqs. (7.26)–(7.30): the metric (7.29), its weak-field limit (7.27)–(7.28) and the curvature scalar at $r = 0$ and $r = 2GM$. Carroll prints the Kretschmann scalar as $12G^2M^2/r^6$; the value is $48G^2M^2/r^6$, as in Tong below.
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.1 (the vacuum solution allows any real mass parameter; $M=0$ is Minkowski spacetime) and §6.1.2, Eq. (6.3) (the Kretschmann scalar $48G^2M^2/r^6$, finite at $r=2GM$).
- C. G. Darwin, "The gravity field of a particle", *Proceedings of the Royal Society of London A* 249 (1959), 180–194. [doi:10.1098/rspa.1959.0015](https://doi.org/10.1098/rspa.1959.0015)
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 5 (metric for a gravitational field) and Lecture 6 (black holes). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 5, "Metric for a gravitational field". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-5)
