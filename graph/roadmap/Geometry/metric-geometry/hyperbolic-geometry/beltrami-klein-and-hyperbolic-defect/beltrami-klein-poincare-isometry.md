# Isometries between the Poincaré ball, the Beltrami–Klein ball and the hyperboloid

The radial map $x \mapsto 2x / (1 + \|x\|^2)$ is an isometry from the Poincaré ball onto the Beltrami–Klein ball, and central projection $(t, y) \mapsto y / t$ is an isometry from the hyperboloid onto the Beltrami–Klein ball; the three models of hyperbolic $n$-space are isometric through these explicit maps.

Let $n \ge 1$ and let $\mathbb{B}^n = \{x \in \mathbb{R}^n : \|x\| < 1\}$ be the open Euclidean unit ball. Write $\mathbb{P}^n$ for $\mathbb{B}^n$ with the Poincaré metric $d_P$, characterised by $\cosh d_P(x, y) = 1 + 2\|x - y\|^2 / ((1 - \|x\|^2)(1 - \|y\|^2))$; write $\mathbb{K}^n$ for $\mathbb{B}^n$ with the Cayley–Klein metric $d_K$ of the Beltrami–Klein model; and write $\mathbb{H}^n = \{(t, y) \in \mathbb{R} \times \mathbb{R}^n : t^2 - \|y\|^2 = 1, \ t > 0\}$ for the upper sheet of the hyperboloid, with the metric $d_H$ given by $\cosh d_H((t, y), (s, z)) = ts - \langle y, z \rangle$ (minus the Lorentz product of signature $(-, +, \dots, +)$, time coordinate first). Define

$$\kappa : \mathbb{H}^n \to \mathbb{K}^n, \quad \kappa(t, y) = \frac{y}{t}, \qquad \rho : \mathbb{P}^n \to \mathbb{K}^n, \quad \rho(x) = \frac{2x}{1 + \|x\|^2},$$

and let $\pi : \mathbb{P}^n \to \mathbb{H}^n$, $\pi(x) = \bigl( (1 + \|x\|^2) / (1 - \|x\|^2), \ 2x / (1 - \|x\|^2) \bigr)$, be the standard correspondence between the Poincaré ball and the hyperboloid. Then:

1. $\kappa$ is a bijective isometry, with inverse $\kappa^{-1}(x) = (1, x) / \sqrt{1 - \|x\|^2}$.
2. $\rho$ is a bijective isometry, with inverse $\rho^{-1}(y) = y / \bigl(1 + \sqrt{1 - \|y\|^2}\bigr)$, and $\rho = \kappa \circ \pi$.
3. $\rho$ is radial: $\rho(x) = \lambda(\|x\|) \, x / \|x\|$ for $x \ne 0$, where $\lambda(r) = 2r / (1 + r^2) = \tanh(2 \operatorname{artanh} r)$, and $\rho(0) = 0$. The same formula defines a homeomorphism of the closed unit ball that restricts to the identity on the sphere $S^{n-1}$.
4. Consequently $\rho$ maps each geodesic of $\mathbb{P}^n$ (a diameter, or an arc of a circle meeting $S^{n-1}$ orthogonally) onto the open Euclidean chord of $\mathbb{B}^n$ with the same two endpoints on $S^{n-1}$.

## Depends on

- [The Beltrami–Klein model of hyperbolic space](beltrami-klein-model.md)
- [The Poincaré ball model](../hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [The hyperboloid model of hyperbolic `n`-space](../hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [To Hyperboloid](../hyperbolic-space/poincare-ball-model/to-hyperboloid.md)

## Proof depends on

- [The Beltrami–Klein model of hyperbolic space](beltrami-klein-model.md)
- [The Poincaré ball model](../hyperbolic-space/poincare-ball-model/poincare-ball.md)
- [The hyperboloid model of hyperbolic `n`-space](../hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [To Hyperboloid](../hyperbolic-space/poincare-ball-model/to-hyperboloid.md)
- [Cosh dist](../hyperbolic-space/hyperboloid-model/cosh-dist.md)
- [The Poincaré ball is isometric to the hyperboloid](../hyperbolic-space/poincare-ball-model/isometry-equiv-hyperboloid.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §2.5 (the conformal and projective representations of the hyperbolic plane and their relation) and §18.4 (hyperbolic geometry on the hyperboloid in Minkowski space).
- R. Benedetti and C. Petronio, *Lectures on Hyperbolic Geometry*, Universitext, Springer, 1992, Chapter A (the hyperboloid, Klein, Poincaré disc and half-space models and the isometries between them).
- J. W. Cannon, W. J. Floyd, R. Kenyon and W. R. Parry, "Hyperbolic geometry", in *Flavors of Geometry*, MSRI Publications 31, Cambridge University Press, 1997, 59–115 (the five models of hyperbolic space and the explicit maps between them).
