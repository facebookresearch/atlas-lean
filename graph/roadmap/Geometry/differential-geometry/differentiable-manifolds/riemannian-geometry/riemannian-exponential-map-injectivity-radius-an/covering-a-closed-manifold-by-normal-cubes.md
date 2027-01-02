# Covering a closed manifold by normal cubes

Let $M$ be a nonempty compact connected smooth Riemannian manifold without boundary, of dimension $m\ge2$, with distance $d$ and Riemannian volume $V$. Let $K>0$ bound the absolute value of the sectional curvatures and let $i_0>0$ be at most the injectivity radius. Put

$$
r=\frac1{\sqrt m}\,\min\Bigl\{\frac{i_0}2,\frac1{\sqrt K}\Bigr\}.
$$

For $x\in M$ choose a linear isometry $\ell_x:\mathbb R^m\to T_xM$ and put $\varphi_x(u)=\exp_x\bigl(2r\,\ell_x(u-(\tfrac12,\dots,\tfrac12))\bigr)$ for $u\in Q=(0,1)^m$, and $Q_x=\varphi_x(Q)$.

1. The map $\varphi_x$ is a diffeomorphism from $Q$ onto an open set $Q_x$ that contains $\{y:d(x,y)<r\}$. For $u,u'\in Q$ one has $d(\varphi_x(u),\varphi_x(u'))\le4r|u-u'|$, and in the coordinates $u$ the volume $V$ has a density $J_x$ with $r^m\le J_x\le(4r)^m$.
2. There are points $x_1,\dots,x_N\in M$ with $N\le(8/r)^m\,V(M)/\omega_m$, where $\omega_m$ is the volume of the unit ball of $\mathbb R^m$, such that the balls $\{y:d(x_i,y)<r/2\}$ cover $M$, the graph on $\{1,\dots,N\}$ with an edge between $i\ne j$ whenever $d(x_i,x_j)<r$ is connected, and $V(Q_{x_i}\cap Q_{x_j})\ge\omega_m(r/4)^m$ for every edge $\{i,j\}$. The diameter of $M$ is at most $Nr$.

## Depends on

- [Is Riemannian Exp](is-riemannian-exp.md)
- [Injectivity Radius](injectivity-radius.md)
- [Sectional curvature](../curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Riemannian volume](../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Rauch comparison theorem](../sphere-theorem/comparison-geometry/rauch-comparison-theorem.md), against the model spaces of curvature $K$ and $-K$
- [Gauss’s lemma on the domain of the exponential](radial-minimisation/radial-gauss-lemma.md)
- [Distance from the centre of a normal ball](radial-minimisation/distance-from-the-centre.md), for the comparison of lengths, which the proof repeats in the ball of radius $i_0$
- [Hopf–Rinow theorem](../hopf-rinow-theorem/hopf-rinow.md), for the completeness of the geodesics

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
