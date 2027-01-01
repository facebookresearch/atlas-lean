# Birkhoff's theorem

Every spherically symmetric solution of the vacuum Einstein equations (for an effective action of $SO(3)$ with $2$-spheres as principal orbits) is locally isometric to a region of the Schwarzschild family, so spherical symmetry alone forces a vacuum spacetime to be static wherever the area radius has spacelike gradient.

Setting: let $(M,g)$ be a smooth, connected, time-oriented four-dimensional Lorentzian manifold of signature $(-,+,+,+)$, in units $G=c=1$, satisfying the vacuum Einstein equations $\mathrm{Ric}(g)=0$. Spherical symmetry means that $SO(3)$ acts effectively on $(M,g)$ by isometries, that its principal orbits are spacelike $2$-spheres, and that all other orbits are fixed points. The area radius $r\colon M\to[0,\infty)$ is defined by $\mathrm{Area}(SO(3)\cdot p)=4\pi r(p)^2$. Near every point of the open set $U=\{r>0\}$ the metric is a warped product

$$
g=h_{ab}(x)\,dx^a dx^b+r(x)^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right),
$$

where $h$ is a Lorentzian metric on the two-dimensional orbit space $Q=U/SO(3)$, and the Hawking mass is $m=\frac{r}{2}\left(1-h^{ab}\partial_a r\,\partial_b r\right)$.

**Theorem (Jebsen 1921; Birkhoff 1923).** Under these hypotheses, on every connected component of $\{r>0,\ dr\neq 0\}$ the Hawking mass $m$ is constant, and every point of that component has a neighbourhood isometric to an open subset of the maximally extended Schwarzschild spacetime of mass $m$ (Minkowski space when $m=0$; for $m<0$, the negative-mass Schwarzschild metric on $r>0$). Where $dr$ is spacelike, the metric takes the form

$$
g=-\left(1-\frac{2m}{r}\right)dt^2+\left(1-\frac{2m}{r}\right)^{-1}dr^2+r^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right),
$$

so $\partial_t$ is a hypersurface-orthogonal timelike Killing field and the solution is static there. Since $\nabla_a\nabla_b r=\frac{m}{r^2}h_{ab}$ in vacuum and $m=\frac r2$ wherever $dr=0$, the set $\{r>0,\ dr=0\}$ has empty interior, so these components are dense in $\{r>0\}$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci curvature](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Schwarzschild metric](../../physical-cosmology/black-holes/schwarzschild-metric.md)

## Proof depends on

- [Kruskal–Szekeres coordinates](../../physical-cosmology/black-holes/kruskal-szekeres-coordinates.md)
- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)

## Expansion

(1) Define effective isometric $SO(3)$ actions with $2$-spheres as principal orbits, the orbit space $Q$ and the area radius $r$, and prove the local warped-product decomposition of a spherically symmetric metric; (2) compute the Ricci tensor of the warped product in terms of $h$, $r$ and the Gauss curvature of $h$, and reduce $\mathrm{Ric}(g)=0$ to equations on $Q$; (3) prove the vacuum identities $\partial_a m=0$ and $\nabla_a\nabla_b r=\frac{m}{r^2}h_{ab}$; (4) show that $k^a=\epsilon^{ab}\nabla_b r$, with $\epsilon$ a local area form of $h$ (a global one only if $Q$ is oriented), lifts to a local Killing field of $g$ with $g(k,k)=-(1-2m/r)$; (5) construct Schwarzschild coordinates $(t,r)$ where $dr$ is spacelike and Eddington–Finkelstein coordinates where $dr$ is null, and assemble a local isometry into the Kruskal extension; (6) verify hypersurface orthogonality of $k$ by the Frobenius criterion to conclude staticity.

## Sources

- J. T. Jebsen, Arkiv för Matematik, Astronomi och Fysik 15 (1921), no. 18; English translation in General Relativity and Gravitation 37 (2005), 2253.
- G. D. Birkhoff, Relativity and Modern Physics, Harvard University Press, Cambridge MA, 1923, p. 253.
- S. W. Hawking and G. F. R. Ellis, The Large Scale Structure of Space-Time, Cambridge University Press, 1973, Appendix B, ISBN 978-0-521-09906-6.
- N. V. Johansen and F. Ravndal, On the discovery of Birkhoff's theorem, General Relativity and Gravitation 38 (2006), 537–540, doi:10.1007/s10714-006-0242-0.
